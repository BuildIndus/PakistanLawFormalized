#!/usr/bin/env python3
"""Archive official Pakistan federal laws (Python 3.9+ standard library only).

Run from anywhere. Existing valid PDFs and archived HTML are reused; use
--refresh-pages to retrieve a fresh index/detail snapshot. For a server with a
broken certificate chain, --insecure allows HTTPS without verification.
"""

import argparse
import hashlib
import html
import http.client
import json
import re
import shutil
import socket
import ssl
import string
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from html.parser import HTMLParser
from pathlib import Path

CODE = "https://pakistancode.gov.pk"
BASE = CODE + "/english/"
ASSEMBLY = "https://na.gov.pk/en/downloads.php"
NA_FALLBACK = "https://na.gov.pk/uploads/documents/6926e060076ed_467.pdf"
CONSTITUTION = BASE + "UY2FqaJw1-apaUY2Fqa-apaUY2Fvbpw%3D-sg-jjjjjjjjjjjjj"
URDU = BASE + "UHyrdu.php"
# This Ministry record has neither a listing caption nor an HTML title.
# The official PDF cover and metadata both identify the Act below.
PDF_COVER_TITLES = {
    "UY2FqaJw1-apaUY2Fqa-apaUY2FsaJw=": "Federal Board of Revenue Act, 2007",
}
VIEWS = {
    "alphabetical": "LGu0xAD",
    "chronological": "LGu0xBD",
    "category": "LGu0xVD",
    "division": "LdJ0xVD",
}
TABS = {
    "primary-legislation": "federal",
    "ordinance": "ordinance",
    "amendment": "amendment",
    "secondary-legislation": "subordinate",
    "repealed": "repealed",
}
BROWSER = "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
COMMENT = re.compile(r"<!--.*?-->", re.S)
PANE = re.compile(r"""<div\b[^>]*\bid=["'](primary-legislation|ordinance|amendment|secondary-legislation|repealed)["'][^>]*>""", re.I)
ROW = re.compile(r"""<div\b[^>]*\bclass=["'][^"']*\baccordion-section-title\b[^"']*["'][^>]*>""", re.I)
ROW_METADATA = re.compile(r"""<div\b[^>]*\bclass=["'][^"']*\baccordion-section-content\b[^"']*["'][^>]*>(.*?)</div\s*>""", re.I | re.S)
YEAR = re.compile(r"\b(?:18|19|20)\d{2}\b")
REPEALED = re.compile(r"\b(?:repealed\s+(?:by|vide|under|on)|repeal(?:ed)?\s+by|repealed\s*\))", re.I)
ACT_TYPES = re.compile(
    r"\b(Act|Ordinance|Order|Regulations?|Rules?|Codes?|Notification|Constitution|"
    r"Proclamation|Resolution|Charter|Decree|Treaty|Convention|Agreement|Scheme)\b",
    re.I,
)


def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def clean(text):
    return " ".join(text.split())


class Markup(HTMLParser):
    def __init__(self, document):
        super().__init__(convert_charrefs=True)
        self.links = []
        self.text = []
        self._href = None
        self._caption = []
        self.feed(document)
        self.close()

    def handle_starttag(self, tag, attrs):
        if tag == "a":
            self.handle_endtag("a")
            self._href = dict(attrs).get("href")
        elif tag == "iframe":
            url = dict(attrs).get("src")
            if url and "/pdffiles/" in url and "#" not in url:
                self.links.append((url, ""))

    def handle_endtag(self, tag):
        if tag == "a" and self._href is not None:
            self.links.append((self._href, clean(" ".join(self._caption))))
            self._href, self._caption = None, []

    def handle_data(self, data):
        self.text.append(data)
        if self._href is not None:
            self._caption.append(data)


def web_url(relative, page):
    """Normalize official URLs without confusing path ampersands with queries."""
    parsed = urllib.parse.urlsplit(urllib.parse.urljoin(page, relative.strip()))
    host = (parsed.hostname or "").lower().removeprefix("www.")
    if host not in {"pakistancode.gov.pk", "na.gov.pk"}:
        return None
    # These routes put parameters after literal '&' in the *path*, including
    # literal '=' separators alongside percent-encoded base64 padding.
    route, separator, suffix = parsed.path.partition("&")
    path = urllib.parse.quote(urllib.parse.unquote(route), safe="/-._~")
    if separator:
        path += separator + urllib.parse.quote(urllib.parse.unquote(suffix), safe="-._~&=")
    return urllib.parse.urlunsplit(("https", host, path, parsed.query, ""))


def detail_slug(url):
    leaf = urllib.parse.unquote(urllib.parse.urlsplit(url).path).rsplit("/", 1)[-1]
    match = re.fullmatch(r"(UY2FqaJw1-[^-]+-[^-]+)(?:-sg-.*|\.php)?", leaf)
    return match.group(1) if match else None


def official_pdf(url):
    if not url:
        return False
    path = urllib.parse.urlsplit(url).path.lower()
    return path.endswith(".pdf") and (path.startswith("/pdffiles/") or path.startswith("/uploads/documents/"))


def marker(label, text):
    match = re.search(r"\b" + re.escape(label) + r"\s*:\s*([^|]+?)(?=\s*\||$)", text, re.I)
    value = re.sub(r"\s+Under Review\b.*", "", match.group(1), flags=re.I).strip(" .") if match else ""
    return value if re.search(r"\d", value) else None


def metadata(text):
    fields = [item.strip(" .") for item in text.split("|")]
    category = fields[0] if fields and re.fullmatch(r"[A-Za-z /&()+-]+ Laws|Law of Evidence", fields[0]) else None
    number = next((part for part in fields if re.fullmatch(
        r"(?:(?:Act|Ordinance|Order|Regulations?|Code|Rules?)\s*(?:No\.?\s*)?)?"
        r"(?:[IVXLCDM]+|\d+(?:[-A-Z]\d*)?)(?:\s+of\s+(?:18|19|20)\d{2})", part, re.I
    )), None)
    archives = re.search(r"\bArchive\s*:?\s*(\d+)", text, re.I)
    return {
        "category": category,
        "act_number": number,
        "promulgation_date": marker("Promulgation Date", text),
        "lapse_date": marker("Lapse Date", text),
        "updated_date": marker("Updated Date", text),
        "archive_count": int(archives.group(1)) if archives else None,
        "review_status": "Under Review" if re.search(r"\bUnder Review\b", text, re.I) else None,
    }


def listing_rows(document, page):
    document = COMMENT.sub("", document)
    panes = list(PANE.finditer(document))
    for block_no, pane in enumerate(panes):
        end = panes[block_no + 1].start() if block_no + 1 < len(panes) else len(document)
        body = document[pane.end():end]
        matches = list(ROW.finditer(body))
        for number, row in enumerate(matches):
            end = matches[number + 1].start() if number + 1 < len(matches) else len(body)
            row_html = body[row.end():end]
            anchor = Markup(row_html.split("</div>", 1)[0])
            for href, title in anchor.links:
                url = web_url(href, page)
                if not url or not detail_slug(url):
                    continue
                fields = ROW_METADATA.search(row_html)
                values = clean(" ".join(Markup(fields.group(1)).text)) if fields else ""
                yield {
                    "title": re.sub(r"^\d+\.(?:\s+|$)", "", title),
                    "detail_url": url,
                    "tab": TABS[pane.group(1).lower()],
                    **metadata(values),
                }


def detail_data(document, page):
    document = COMMENT.sub("", document)
    links = Markup(document).links
    download = re.search(r"""<div\b[^>]*\bid=["']download["'][^>]*>(.*?)</div\s*>""", document, re.I | re.S)
    preferred = Markup(download.group(1)).links if download else []
    urls = list(dict.fromkeys(
        url for href, _ in preferred + links if official_pdf(url := web_url(href, page))
    ))
    if not urls:
        viewer = re.search(r"ViewerJS/#\.\./(pdffiles/[^<>\"'\s]+\.pdf)", document, re.I)
        if viewer:
            urls.append(web_url("/" + html.unescape(viewer.group(1)), page))
    title_match = re.search(r"<title\b[^>]*>(.*?)</title\s*>", document, re.I | re.S)
    title = clean(html.unescape(title_match.group(1))) if title_match else None
    if not title or title.casefold() == "pakistan code":
        title = None
    return {"detail_title": title, "pdf_url": urls[0] if urls else None, "additional_pdf_urls": urls[1:]}


def atomic_write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".part")
    try:
        temporary.write_bytes(data)
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def write_json(path, data):
    atomic_write(path, (json.dumps(data, ensure_ascii=False, indent=2) + "\n").encode())


def decode_html(data):
    """Decode HTML as strict UTF-8, falling back to Windows-1252 for legacy bytes (e.g. 0x92)."""
    try:
        return data.decode("utf-8")
    except UnicodeDecodeError:
        return data.decode("cp1252", errors="replace")


def is_valid_pdf_bytes(data):
    if len(data) <= 500 or not data.startswith(b"%PDF-"):
        return False
    tail = data[-4096:]
    return b"%%EOF" in tail and (b"startxref" in tail or b"xref" in data or b"/Root" in data)


def file_valid(path, expected_sha256=None, expected_size=None):
    try:
        stat = path.stat()
        if stat.st_size <= 500:
            return False
        if expected_size is not None and stat.st_size != expected_size:
            return False
        with path.open("rb") as stream:
            head = stream.read(5)
            if head != b"%PDF-":
                return False
            tail_start = max(0, stat.st_size - 4096)
            stream.seek(tail_start)
            tail = stream.read(4096)
            if b"%%EOF" not in tail:
                return False
            if b"startxref" not in tail:
                stream.seek(0)
                body = stream.read()
                if b"xref" not in body and b"/Root" not in body:
                    return False
            if expected_sha256 is not None:
                stream.seek(0)
                digest = hashlib.sha256()
                for block in iter(lambda: stream.read(1 << 20), b""):
                    digest.update(block)
                if digest.hexdigest() != expected_sha256:
                    return False
        return True
    except FileNotFoundError:
        return False


def file_info(path):
    with path.open("rb") as stream:
        digest = hashlib.sha256()
        for block in iter(lambda: stream.read(1 << 20), b""):
            digest.update(block)
    stat = path.stat()
    return {
        "sha256": digest.hexdigest(), "size_bytes": stat.st_size, "is_valid_pdf": True,
        "fetched_at": datetime.fromtimestamp(stat.st_mtime, timezone.utc).isoformat(timespec="seconds"),
    }


class Archive:
    def __init__(self, root, args):
        self.root = root
        self.args = args
        self.ssl = ssl._create_unverified_context() if args.insecure else ssl.create_default_context()
        self.html_retrieved = set()
        self.lock = threading.Lock()
        self.pdf_locks = defaultdict(threading.Lock)

    def request(self, url, validate):
        for attempt in range(self.args.retries + 1):
            try:
                request = urllib.request.Request(url, headers={"User-Agent": BROWSER, "Accept": "*/*"})
                with urllib.request.urlopen(request, context=self.ssl, timeout=self.args.timeout) as response:
                    if not web_url(response.geturl(), url):
                        raise ValueError(f"unofficial redirect target: {response.geturl()}")
                    data = response.read()
                validate(data)
                return data
            except (OSError, ValueError, http.client.HTTPException) as error:
                # A permanent response is still rechecked in the final retry pass.
                if isinstance(error, urllib.error.HTTPError) and 400 <= error.code < 500 and error.code not in {408, 425, 429}:
                    raise
                if attempt == self.args.retries:
                    raise
                time.sleep(min(2 ** attempt, 20))
        raise AssertionError("unreachable")

    def html_path(self, url):
        slug = re.sub(r"[^a-zA-Z0-9]+", "-", detail_slug(url) or urllib.parse.urlsplit(url).path.rsplit("/", 1)[-1]).strip("-")
        digest = hashlib.sha256(url.encode()).hexdigest()[:16]
        group = "details" if detail_slug(url) else "listings"
        return self.root / "pages" / group / f"{slug[:76]}-{digest}.html"

    def page(self, url, validate=lambda _: None):
        path = self.html_path(url)
        with self.lock:
            was_retrieved = url in self.html_retrieved
        if path.is_file() and (not self.args.refresh_pages or was_retrieved):
            result = decode_html(path.read_bytes())
            try:
                validate(result)
            except ValueError:
                pass  # retry an incomplete or malformed cached response from the source
            else:
                return result

        def check(data):
            if not re.search(rb"<(?:!doctype|html|head)\b", data[:16384], re.I):
                raise ValueError("response is not an HTML document")
            validate(decode_html(data))

        data = self.request(url, check)
        atomic_write(path, data)
        with self.lock:
            self.html_retrieved.add(url)
        return decode_html(data)

    def pdf(self, url, relative, expected_sha256=None, expected_size=None):
        path = self.root / relative
        with self.lock:
            lock = self.pdf_locks[relative]
        with lock:
            if not file_valid(path, expected_sha256=expected_sha256, expected_size=expected_size):
                def check(data):
                    if not is_valid_pdf_bytes(data):
                        raise ValueError(f"response has {len(data)} bytes and starts with {data[:24]!r}, not a complete PDF")

                atomic_write(path, self.request(url, check))
            return file_info(path)


def failure(url, error, stage):
    return {"url": url, "stage": stage, "error": f"{type(error).__name__}: {error}"}


def index_validator(view, root):
    def validate(document):
        needed = r"<title[^>]*>\s*Pakistan Code\b" if root else r"""id=["']primary-legislation["']"""
        if not re.search(needed, document, re.I):
            raise ValueError(f"{view} listing marker absent (possible upstream error response)")
    return validate


def view_links(document, page, view):
    prefix = VIEWS[view]
    for href, name in Markup(document).links:
        url = web_url(href, page)
        if not url:
            continue
        split = urllib.parse.urlsplit(url)
        leaf = urllib.parse.unquote(split.path).rsplit("/", 1)[-1]
        query = urllib.parse.parse_qs(split.query)
        if view in {"alphabetical", "chronological"} and leaf in {prefix, prefix + ".php"}:
            key = "alp" if view == "alphabetical" else "year"
            val = query.get(key, [""])[0]
            action = query.get("action", [""])[0]
            if val and action == "inactive":
                yield (url, name)
        elif view in {"category", "division"} and leaf.startswith(prefix) and re.search(r"(?:[?&])catid=\d+", url):
            yield (url, name)


def second_page(url):
    return re.sub(r"([?&]page=)1\b", r"\g<1>2", url)


def discover(archive, executor):
    pages, errors = {}, {}
    pending = {}
    scheduled = set()

    def enqueue(view, url, name="", root=False):
        if url not in scheduled:
            scheduled.add(url)
            pending[executor.submit(archive.page, url, index_validator(view, root))] = (view, url, name, root)

    def enqueue_letters():
        for letter in string.ascii_uppercase:
            enqueue("alphabetical", BASE + f"LGu0xAD?alp={letter}&page=1&action=inactive", letter)

    def absorb(view, url, name, root, document):
        rows = list(listing_rows(document, url))
        pages[url] = (view, name, rows)
        for extra_url, extra_name in view_links(document, url, view):
            enqueue(view, extra_url, extra_name)
        # On this installation filters render all records and expose no next
        # control. Probe page 2 independently; if it returns records, walk
        # further until empty or repeating. Explicit pagination is always followed.
        if view in {"alphabetical", "chronological"} and re.search(r"[?&]page=1\b", url) and rows:
            enqueue(view, second_page(url), name)
        match = re.search(r"([?&]page=)(\d+)", url)
        if match and int(match[2]) >= 2 and rows:
            page_no = int(match[2])
            previous = url[:match.start(2)] + str(page_no - 1) + url[match.end():]
            forward = url[:match.start(2)] + str(page_no + 1) + url[match.end():]
            prior_urls = {item["detail_url"] for item in pages.get(previous, (None, None, []))[2]}
            current_urls = {item["detail_url"] for item in rows}
            # Stop only when a page repeats the exact same set as the prior page
            # (meaning the server ignored the page parameter), not merely a smaller final overlap.
            if prior_urls and current_urls != prior_urls:
                enqueue(view, forward, name)

    for view, prefix in VIEWS.items():
        enqueue(view, BASE + prefix + ".php", root=True)
    enqueue_letters()

    def drain():
        while pending:
            future = next(as_completed(tuple(pending)))
            view, url, name, root = pending.pop(future)
            try:
                absorb(view, url, name, root, future.result())
            except Exception as error:
                errors[url] = (view, url, name, root, failure(url, error, "listing"))
            if (len(pages) + len(errors)) % 20 == 0:
                print(f"Index: {len(pages)} pages cached, {len(errors)} errors, {len(pending)} queued", flush=True)
    drain()
    if errors:
        print(f"Retrying {len(errors)} index pages", flush=True)
        for view, url, name, root, _ in list(errors.values()):
            scheduled.remove(url)
            enqueue(view, url, name, root)
        errors.clear()
        drain()
    return pages, [entry[-1] for entry in errors.values()]


def row_data(slug, records):
    rows = sorted(records, key=lambda r: (
        r["tab"] != "federal", {"alphabetical": 0, "chronological": 1, "category": 2, "division": 3}.get(r["view"], 4), r["source"],
    ))
    listing_title = next((row["title"] for row in rows if row["title"]), None)
    title = listing_title or PDF_COVER_TITLES.get(slug, slug)
    # A cited repealing law's year should not replace the statute's own year.
    core = re.split(r"[\[(]\s*Repeal(?:ed)?\s+by\b", title, flags=re.I)[0]
    years = YEAR.findall(core)
    cutoff = re.search(r",\s*((?:18|19|20)\d{2})\b", core)
    type_matches = ACT_TYPES.findall(re.sub(r"\([^()]*\)", "", core))
    law_type = type_matches[-1].capitalize() if type_matches else None
    if law_type is None and re.search(r"^Constitution\b", title, re.I):
        law_type = "Constitution"
    if law_type is None and title.casefold() == "estacode":
        law_type = "Code"
    title_slug = re.sub("[^a-z0-9]+", "-", title.casefold()).strip("-")[:80].rstrip("-")
    return {
        "id": f"{title_slug or 'law'}-{hashlib.sha256(slug.encode()).hexdigest()[:12]}",
        "title": title, "title_source": "listing" if listing_title else "official_pdf_cover" if slug in PDF_COVER_TITLES else "unlabeled_detail_slug",
        "detail_url": rows[0]["detail_url"],
        "letter": next((row["filter"] for row in rows if row["view"] == "alphabetical" and row["filter"] in string.ascii_uppercase and len(row["filter"]) == 1), title.lstrip()[0].upper()),
        "year_from_title": int(cutoff[1]) if cutoff else int(years[-1]) if years else None,
        "act_type": law_type,
        **{key: next((row[key] for row in rows if row.get(key) is not None), None) for key in metadata("")},
        "listing_views": sorted({row["view"] for row in rows}),
        "listing_tabs": sorted({row["tab"] for row in rows}),
        "listing_urls": sorted({row["source"] for row in rows}),
        "alternate_detail_urls": sorted({row["detail_url"] for row in rows} - {rows[0]["detail_url"]}),
        "division": sorted({row["filter"] for row in rows if row["view"] == "division" and row["filter"]}),
    }


def catalog(pages):
    found = defaultdict(list)
    view_sets, tab_sets = defaultdict(set), defaultdict(set)
    rows_per_page = {}
    for source, (view, name, rows) in pages.items():
        rows_per_page[source] = {"view": view, "filter": name or None, "tabs": dict(Counter(row["tab"] for row in rows))}
        for row in rows:
            slug = detail_slug(row["detail_url"])
            found[slug].append({**row, "view": view, "source": source, "filter": name})
            tab_sets[row["tab"]].add(slug)
            if row["tab"] == "federal":
                view_sets[view].add(slug)
    repealed = {
        slug for slug, rows in found.items()
        if any(row["tab"] == "repealed" or REPEALED.search(row["title"]) for row in rows)
    }
    active = set().union(*view_sets.values()) - repealed
    active.add(detail_slug(CONSTITUTION))
    if not found[detail_slug(CONSTITUTION)]:
        found[detail_slug(CONSTITUTION)].append({
            "title": "Constitution of the Islamic Republic of Pakistan",
            "detail_url": CONSTITUTION, "tab": "federal", "view": "constitution", "source": CONSTITUTION,
            "filter": "",
        })
    order = lambda item: (item["title"].casefold(), item["detail_url"])
    laws = sorted((row_data(slug, found[slug]) for slug in active), key=order)
    historical = sorted((row_data(slug, found[slug]) for slug in repealed), key=order)
    report = {
        "pages": dict(sorted(rows_per_page.items())),
        "view_counts_federal_tab": {view: len(view_sets[view]) for view in VIEWS},
        "view_counts_active_after_explicit_repeal_filter": {view: len(view_sets[view] & active) for view in VIEWS},
        "view_only_active_counts": {
            view: len((view_sets[view] - set().union(*(view_sets[other] for other in VIEWS if other != view))) & active)
            for view in VIEWS
        },
        "tab_counts_unique_detail_slugs": {tab: len(tab_sets[tab]) for tab in sorted(set(TABS.values()))},
        "repealed_count": len(historical),
        "repealed_index_method": "Explicit repeal notices in official index titles or dedicated repealed tab rows if present; a repealing Act is not a repealed Act.",
        "active_status_method": "Union of federal tabs minus explicitly repealed titles. Absence of a repeal notice is not proof that legislation is in force.",
    }
    return laws, historical, report


EMPTY_PDF = {"pdf_url": None, "pdf_file": None, "sha256": None, "size_bytes": None, "is_valid_pdf": False, "fetched_at": None}


def pdf_relative(url, directory):
    leaf = urllib.parse.unquote(urllib.parse.urlsplit(url).path).rsplit("/", 1)[-1]
    stem = re.sub("[^A-Za-z0-9_.-]", "-", leaf[:-4]).strip(".-")[:100] or "document"
    digest = hashlib.sha256(url.encode()).hexdigest()[:12]
    return f"{directory}/{stem}-{digest}.pdf"


def require_detail(document, url):
    detail = detail_data(document, url)
    if not detail["pdf_url"]:
        raise ValueError("no official PDF link found in detail page")
    return detail


def download_law(archive, law, expected_pdf_file=None, expected_sha256=None, expected_size=None):
    result = {**EMPTY_PDF, **law, "error": None}
    error = None
    for url in [law["detail_url"], *law["alternate_detail_urls"]]:
        try:
            detail = require_detail(archive.page(url, lambda document: require_detail(document, url)), url)
            result.update(detail)
            result["pdf_file"] = pdf_relative(result["pdf_url"], "pdfs")
            break
        except Exception as exc:
            error = failure(url, exc, "detail")
    if not result["pdf_url"]:
        if expected_pdf_file and expected_sha256 is not None:
            result["pdf_file"] = expected_pdf_file
            result["sha256"] = expected_sha256
            result["size_bytes"] = expected_size
        return {**result, "error": error}
    match_expected = expected_pdf_file is None or result["pdf_file"] == expected_pdf_file
    exp_sha = expected_sha256 if match_expected else None
    exp_size = expected_size if match_expected else None
    try:
        result.update(archive.pdf(
            result["pdf_url"], result["pdf_file"],
            expected_sha256=exp_sha, expected_size=exp_size,
        ))
    except Exception as exc:
        result["error"] = failure(result["pdf_url"], exc, "pdf")
        if exp_sha is not None:
            result["sha256"] = exp_sha
            result["size_bytes"] = exp_size
    return result


def deduplicate(rows):
    groups = {}
    for row in rows:
        key = row["pdf_url"] or row["detail_url"]
        if key not in groups:
            groups[key] = row.copy()
            continue
        primary = groups[key]
        primary.setdefault("pdf_aliases", []).append({
            "id": row["id"], "title": row["title"], "detail_url": row["detail_url"],
        })
        if row["is_valid_pdf"] and not primary["is_valid_pdf"]:
            for field in ("sha256", "size_bytes", "is_valid_pdf", "fetched_at", "error"):
                primary[field] = row[field]
    return [{"index": i, **row} for i, row in enumerate(groups.values(), 1)]


def download_manifest(archive, executor, laws):
    results = {}
    prior_expected = {}
    path = archive.root / "manifest.json"
    if path.is_file():
        for entry in json.loads(path.read_text()):
            if entry.get("is_valid_pdf") and (not entry.get("pdf_file") or not entry.get("sha256") or entry.get("size_bytes") is None):
                raise ValueError(f"corrupted manifest entry {entry.get('id')!r}: is_valid_pdf=True without pdf_file/sha256/size_bytes")
            if entry.get("pdf_file") and entry.get("sha256") and entry.get("size_bytes") is not None:
                expected = (entry["pdf_file"], entry["sha256"], entry["size_bytes"])
                prior_expected[entry["id"]] = expected
                for alias in entry.get("pdf_aliases") or []:
                    if alias.get("id"):
                        prior_expected[alias["id"]] = expected
                if (
                    not archive.args.refresh_pages
                    and entry.get("is_valid_pdf")
                    and file_valid(
                        archive.root / entry["pdf_file"],
                        expected_sha256=entry["sha256"],
                        expected_size=entry["size_bytes"],
                    )
                ):
                    cached = {key: entry[key] for key in (
                        *EMPTY_PDF, "detail_title", "additional_pdf_urls",
                    ) if key in entry}
                    results[entry["id"]] = cached
                    for alias in entry.get("pdf_aliases") or []:
                        if alias.get("id"):
                            results[alias["id"]] = cached

    def checkpoint():
        rows = []
        for law in laws:
            row = {**EMPTY_PDF, **law, "error": None}
            if law["id"] in results:
                row.update(results[law["id"]])
            elif law["id"] in prior_expected:
                pfile, psha, psize = prior_expected[law["id"]]
                row.update(pdf_file=pfile, sha256=psha, size_bytes=psize)
            rows.append(row)
        rows = deduplicate(rows)
        write_json(path, rows)
        return rows

    def attempt(items):
        pending = {
            executor.submit(
                download_law, archive, law,
                *prior_expected.get(law["id"], (None, None, None)),
            ): law
            for law in items
        }
        for count, future in enumerate(as_completed(pending), 1):
            law = pending[future]
            results[law["id"]] = future.result()
            if count % 25 == 0 or count == len(pending):
                rows = checkpoint()
                print(f"English PDF: {sum(row['is_valid_pdf'] for row in rows)}/{len(rows)} valid, {count}/{len(pending)} requests processed", flush=True)

    checkpoint()
    todo = [law for law in laws if law["id"] not in results]
    if todo:
        attempt(todo)
    failures = [law for law in laws if results.get(law["id"], {}).get("error")]
    if failures:
        print(f"Retrying {len(failures)} English statute failures", flush=True)
        attempt(failures)
    return checkpoint()


def simple_download(archive, url, title, path, expected_sha256=None, expected_size=None, **extra):
    row = {**EMPTY_PDF, **extra, "title": title, "pdf_url": url, "pdf_file": path, "error": None}
    try:
        row.update(archive.pdf(url, path, expected_sha256=expected_sha256, expected_size=expected_size))
    except Exception as exc:
        row["error"] = failure(url, exc, "pdf")
        if expected_sha256 is not None:
            row["sha256"] = expected_sha256
            row["size_bytes"] = expected_size
    return row


def _prior_simple_digests(manifest_path, key=None):
    expected = {}
    if not manifest_path.is_file():
        return expected
    data = json.loads(manifest_path.read_text())
    entries = data.get(key, []) if key else data
    for entry in entries:
        if entry.get("is_valid_pdf") and (not entry.get("pdf_file") or not entry.get("sha256") or entry.get("size_bytes") is None):
            raise ValueError(f"corrupted manifest entry in {manifest_path.name}: is_valid_pdf=True without pdf_file/sha256/size_bytes")
        if entry.get("pdf_file") and entry.get("sha256") and entry.get("size_bytes") is not None:
            expected[entry["pdf_file"]] = (entry["sha256"], entry["size_bytes"])
    return expected


def urdu(archive, executor):
    output = archive.root / "urdu-manifest.json"
    prior_expected = _prior_simple_digests(output)
    queue, visited, identified, errors = [URDU], set(), {}, []
    while queue:
        page = queue.pop()
        if page in visited:
            continue
        visited.add(page)
        try:
            for href, title in Markup(archive.page(page)).links:
                url = web_url(href, page)
                if official_pdf(url):
                    identified.setdefault(url, (title, page))
                elif url and re.search(r"/UHyrdu(?:\.php)?\?", url, re.I) and url not in visited:
                    queue.append(url)
        except Exception as exc:
            errors.append(failure(page, exc, "urdu-listing"))
    items = [(url, title, pdf_relative(url, "urdu-pdfs"), page) for url, (title, page) in identified.items()]
    initial = []
    for url, title, saved, page in items:
        row = {**EMPTY_PDF, "title": title, "pdf_url": url, "pdf_file": saved, "index_url": page, "error": None}
        if saved in prior_expected:
            row["sha256"], row["size_bytes"] = prior_expected[saved]
        initial.append(row)
    write_json(output, initial)
    if archive.args.skip_urdu_pdfs:
        return initial, errors
    rows = initial.copy()
    pending = {
        executor.submit(
            simple_download, archive, *item[:3],
            *prior_expected.get(item[2], (None, None)),
            index_url=item[3],
        ): pos
        for pos, item in enumerate(items)
    }
    for count, future in enumerate(as_completed(pending), 1):
        rows[pending[future]] = future.result()
        if count % 10 == 0:
            write_json(output, rows)
    for i, row in enumerate(rows):
        if row["error"]:
            rows[i] = simple_download(
                archive, *items[i][:3],
                *prior_expected.get(items[i][2], (None, None)),
                index_url=items[i][3],
            )
    write_json(output, rows)
    return rows, errors + [row["error"] for row in rows if row["error"]]


def inspect_constitution(path):
    """Optional local Poppler inspection; downloading does not require it."""
    if not shutil.which("pdftotext"):
        return {"inspection": "pdftotext not installed; inspect cover and amendment notes manually"}
    command = ["pdftotext", "-layout", str(path), "-"]
    result = subprocess.run(command, capture_output=True, text=True, encoding="utf-8", errors="replace")
    if result.returncode:
        return {"inspection": result.stderr.strip()}
    evidence = {}
    for ordinal, number in (("Fifth", 25), ("Sixth", 26), ("Seventh", 27), ("Eighth", 28)):
        match = re.search(rf"\bTwenty[-\s]+{ordinal}\s+(?:Amendment|Amdt\.?)", result.stdout, re.I)
        if match:
            evidence[str(number)] = clean(result.stdout[max(0, match.start() - 75):match.end() + 65])
    pages = result.stdout.split("\f")
    data = {"amendment_text_evidence": evidence, "latest_amendment_observed": max(map(int, evidence), default=None),
            "cover_explicitly_states_27th": bool(re.search(r"As amended upto the Twenty-Seventh Amendment", "\n".join(pages[:4]), re.I))}
    if shutil.which("pdfinfo"):
        info = subprocess.run(["pdfinfo", "-isodates", str(path)], capture_output=True, text=True)
        for line in info.stdout.splitlines():
            key, _, value = line.partition(":")
            if key in {"CreationDate", "ModDate", "Pages"}:
                data[key] = value.strip()
    return data


def constitutions(archive):
    manifest_path = archive.root / "constitution" / "manifest.json"
    prior_expected = _prior_simple_digests(manifest_path, key="documents")
    rows, errors = [], []
    try:
        page = archive.page(CONSTITUTION)
        url = detail_data(page, CONSTITUTION)["pdf_url"]
        if not url:
            raise ValueError("Pakistan Code constitution detail page lacks PDF URL")
        rel = pdf_relative(url, "constitution")
        rows.append(simple_download(archive, url, "Constitution of the Islamic Republic of Pakistan",
                                    rel, *prior_expected.get(rel, (None, None)),
                                    publisher="Pakistan Code (Ministry of Law and Justice)", source_url=CONSTITUTION))
    except Exception as exc:
        errors.append(failure(CONSTITUTION, exc, "constitution-detail"))
    url, title = NA_FALLBACK, "Constitution of the Islamic Republic of Pakistan (English)"
    try:
        # In the Assembly downloads index each label and download anchor share a paragraph.
        page = archive.page(ASSEMBLY)
        for block in re.split(r"<p\b[^>]*>", page, flags=re.I):
            if re.match(r"\s*Constitution of the Islamic Republic of Pakistan\b", block, re.I):
                label = clean(" ".join(Markup(block.split("<br", 1)[0]).text))
                urls = [candidate for href, _ in Markup(block).links if official_pdf(candidate := web_url(href, ASSEMBLY))]
                if "(English)" in label and urls:
                    url, title = urls[0], label
                    break
    except Exception as exc:
        errors.append(failure(ASSEMBLY, exc, "constitution-index"))
    rel = pdf_relative(url, "constitution")
    rows.append(simple_download(archive, url, title, rel, *prior_expected.get(rel, (None, None)),
                                publisher="National Assembly of Pakistan", source_url=ASSEMBLY))
    for row in rows:
        if row["error"]:
            retried = simple_download(archive, row["pdf_url"], row["title"], row["pdf_file"],
                                      *prior_expected.get(row["pdf_file"], (None, None)),
                                      publisher=row["publisher"], source_url=row["source_url"])
            row.update(retried)
        if row["is_valid_pdf"]:
            try:
                row.update(inspect_constitution(archive.root / row["pdf_file"]))
            except OSError as exc:
                row["inspection"] = str(exc)
    inspected = [row for row in rows if row["is_valid_pdf"] and row.get("latest_amendment_observed")]
    newest_amendment = max((row["latest_amendment_observed"] for row in inspected), default=None)
    newest_artifact = max((row for row in rows if row.get("CreationDate")), key=lambda row: row["CreationDate"], default=None)
    write_json(archive.root / "constitution" / "manifest.json", {
        "documents": rows,
        "newest_amendment_observed": newest_amendment,
        "newest_verified_amendment_files": [row["pdf_file"] for row in inspected if row["latest_amendment_observed"] == newest_amendment],
        "newest_pdf_artifact_by_creation_date": newest_artifact["pdf_file"] if newest_artifact else None,
        "comparison_note": "PDF creation timestamps are not legislative consolidation dates. National Assembly edition label states its consolidation cutoff.",
        "errors": errors + [row["error"] for row in rows if row["error"]],
    })
    return rows, errors + [row["error"] for row in rows if row["error"]]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, default=Path(__file__).resolve().parents[1] / "src-data")
    cli.add_argument("--workers", type=int, default=8)
    cli.add_argument("--timeout", type=float, default=30)
    cli.add_argument("--retries", type=int, default=4, help="retries per request, before the final retry pass")
    cli.add_argument("--insecure", action="store_true", help="opt in to ignoring TLS certificate verification")
    cli.add_argument("--refresh-pages", action="store_true", help="refresh cached index and detail HTML; reuse valid PDFs")
    cli.add_argument("--skip-urdu-pdfs", action="store_true", help="archive Urdu links without downloading their PDFs")
    cli.add_argument("--supplements-only", action="store_true", help="download the Constitution and Urdu PDFs without the English index")
    cli.add_argument("--skip-supplements", action="store_true", help="crawl only the English statute indexes and PDFs")
    args = cli.parse_args()
    if args.workers < 1 or args.timeout <= 0 or args.retries < 0:
        cli.error("workers and timeout must be positive; retries must be nonnegative")
    if args.supplements_only and args.skip_supplements:
        cli.error("--supplements-only and --skip-supplements cannot be combined")
    # A single DNS lookup per official host avoids repeatedly asking the
    # resolver for thousands of short-lived HTTP connections. The TLS
    # connection still uses the official hostname for SNI and verification.
    resolver, addresses = socket.getaddrinfo, {}
    hosts = ("pakistancode.gov.pk", "na.gov.pk")
    with ThreadPoolExecutor(max_workers=2) as pool:
        for host, future in [(host, pool.submit(resolver, host, 443, 0, socket.SOCK_STREAM)) for host in hosts]:
            try:
                addresses[host] = future.result()
            except OSError:
                pass  # ordinary urllib resolution and retries still apply

    def cached_dns(host, port, family=0, type=0, proto=0, flags=0):
        if host in addresses and port == 443 and family == 0 and type == socket.SOCK_STREAM and not proto and not flags:
            return addresses[host]
        return resolver(host, port, family, type, proto, flags)

    socket.getaddrinfo = cached_dns
    archive = Archive(args.out.resolve(), args)
    errors, supplementary = [], {}
    if not args.skip_supplements:
        with ThreadPoolExecutor(max_workers=args.workers) as pool:
            crows, cerr = constitutions(archive)
            urows, uerr = urdu(archive, pool)
        errors.extend(cerr + uerr)
        supplementary = {
            "constitution_pdfs": sum(row["is_valid_pdf"] for row in crows),
            "urdu_links": len(urows), "urdu_valid_pdfs": sum(row["is_valid_pdf"] for row in urows),
        }
        if args.supplements_only:
            print(json.dumps({**supplementary, "errors": errors}, ensure_ascii=False, indent=2))
            return bool(errors)
    else:
        for name, relative in (("constitution", "constitution/manifest.json"), ("urdu", "urdu-manifest.json")):
            manifest = archive.root / relative
            if manifest.is_file():
                previous_rows = json.loads(manifest.read_text())
                if name == "constitution":
                    previous_rows = previous_rows["documents"]
                supplementary[f"{name}_valid_pdfs"] = sum(row["is_valid_pdf"] for row in previous_rows)
                if name == "urdu":
                    supplementary["urdu_links"] = len(previous_rows)
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        pages, listing_errors = discover(archive, pool)
        laws, repealed, discovery = catalog(pages)
        non_const_laws = [law for law in laws if law["detail_url"] != CONSTITUTION]
        if not non_const_laws:
            errors.append(failure(BASE, ValueError("discovered 0 federal statutes (possible upstream error template)"), "discover"))
        write_json(archive.root / "discovery.json", discovery)
        write_json(archive.root / "repealed-index.json", [{"index": i, **row} for i, row in enumerate(repealed, 1)])
        print(f"Discovered {len(laws)} English active-candidate detail slugs; {len(repealed)} explicitly repealed entries", flush=True)
        rows = download_manifest(archive, pool, laws)
    errors.extend(listing_errors)
    errors.extend(row["error"] for row in rows if row["error"])
    disk_paths = {path.relative_to(archive.root).as_posix() for path in (archive.root / "pdfs").glob("*.pdf") if file_valid(path)}
    manifest_paths = {row["pdf_file"] for row in rows if row["is_valid_pdf"]}
    size = sum(row["size_bytes"] or 0 for row in rows)
    summary = {
        "timestamp": now(), "total_discovered": len(laws), "total_after_pdf_url_deduplication": len(rows),
        "tls_certificate_verification": not args.insecure,
        "total_downloaded": len(manifest_paths), "total_valid_pdfs": len(manifest_paths),
        "valid_pdfs_on_disk": len(disk_paths), "unreferenced_pdfs": sorted(disk_paths - manifest_paths),
        "missing_valid_pdf_files": sorted(manifest_paths - disk_paths),
        "total_bytes": size, "total_mb": round(size / 1_000_000, 2),
        "repealed_index_entries": len(repealed),
        "listing_pages_archived": len(pages), "failed_urls": errors, **supplementary,
    }
    write_json(archive.root / "fetch-summary.json", summary)
    print(json.dumps(summary, ensure_ascii=False, indent=2))
    return bool(errors or disk_paths != manifest_paths)


if __name__ == "__main__":
    sys.exit(main())
