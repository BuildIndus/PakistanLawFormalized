import Statutes.Source

/-!
# Civic Land-Control, Provincial Taxation, Foodstuffs-Control and Public-Safety Statutes

Exact statutory rules from **12 federal and West Pakistan civic-control, provincial-taxation,
foodstuffs-control, and public-safety statutes**, each verified directly against its official
primary-source PDF in `src-data/pdfs/`, with every formalized rule anchored immediately beneath
its verbatim `StatutoryText`:

1. **Land Control (Karachi Division) Act, 1952 (XI of 1952)** — Karachi Division extent (s. 1(2));
   controlled-area Gazette + `≥ 2` local-newspaper publication (s. 3); prior written building
   permission (ss. 5–6); notice-set removal and eviction periods with Authorised Officer extension
   and simultaneous occupier notice (ss. 7–11); fine up to Rs. 1,000 or in default simple
   imprisonment up to 6 months (s. 13, omitting s. 9(1)); summary trial on prosecution application
   (s. 14); prior written cognizance sanction (s. 15); 15-day appeal to Commissioner for ss. 5–9, 11
   and Civil Court ouster (ss. 16–17); land-revenue cost recovery and non-prejudice (ss. 22–23).
2. **Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)** —
   major-port extent and First Class Magistrate Authorized Officer (ss. 1(2), 2(b), 2(e));
   two-stage notice/complaint/demolition procedure (ss. 3–4); absolute sunset-to-sunrise eviction
   ban (s. 4(3)); 15-day appeal to DM/ADM with mandatory bilateral hearing proviso (s. 5(1)–(2));
   demolition-cost auction settlement with exact deficit/surplus conservation (s. 7); rent arrears
   and interest recovery (s. 8); court ouster (s. 9).
3. **Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)** — whole of
   Pakistan extent and retroactive 15 August 1947 encumbrance-free vesting in Federal Government
   (ss. 1(2), 2); prior written Federal Government approval for disposal (s. 3(2)); notice of not
   less than 15 days (read as 15 clear days) and minimum 3-month rent default threshold for summary
   eviction (s. 3(3)); objection
   adjudication (s. 3A); 3-month appeal from order date (s. 3B); 30-day revision from order
   communication with mandatory hearing proviso (s. 3C); special Sale Proceeds Account, conclusive
   title certificate, and post-status-determination adjustment (ss. 4, 5, 7); exemption from legal
   process, broad ouster, and land-revenue recovery (ss. 5B(2), 5C).
4. **West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 (W.P. Act XXV of 1958)** —
   Miani Sahib Graveyard, Lahore extent and notified extension (s. 1(2)); corporate Committee with
   Chairman (s. 3; member count, term, and quorum delegated to rules under s. 19(2)); 3-month
   exclusion application clock (s. 6); District & Sessions Judge Tribunal qualification (s. 7);
   1-year post-exclusion acquisition clock (s. 8(2)); 9-month cap on building-material removal
   period (s. 9 proviso); District Magistrate forcible removal (s. 10); 1-month High Court appeal
   (s. 11); trust vesting (s. 13); 3-month / Rs. 1,000 / both penalty and authorised-complaint
   cognizance gate (ss. 20–21).
5. **West Pakistan Horse-race Betting Tax Act, 1958 (W.P. Act IV of 1958)** — West Pakistan except
   Tribal Areas extent (s. 1(2)); 20% ceilings on totalizator tax (s. 3(1)) and book-maker betting
   tax (s. 4(1)) with no statutory minimum-stake exemption; manager-to-book-maker liability shift
   (s. 6 proviso, at the Director's discretion: "may pass an order"); per-meeting tax not exceeding
   Rs. 500 in lieu (s. 7); reasoned exemption notifications (s. 9);
   administrative evasion penalty up to `max (5 * tax) 1000` in addition to tax after mandatory
   show-cause hearing (s. 10(1)(a)); Rs. 500 contravention fine (s. 10(1)(b)); 30-day appeal
   excluding copying time (s. 10(2)); Government revision hearing proviso (s. 10(4)).
6. **West Pakistan Tobacco Vend Act, 1958 (W.P. Act XXXVIII of 1958)** — West Pakistan except Tribal
   Areas extent and retrospective 1 April 1958 commencement (s. 1(2)–(3)); urban-area retail
   licensing with tobacco-grower exemption and no wholesale licensing (ss. 2(h), 3); Rs. 100 fine
   and licence suspension/cancellation (s. 5); additional licence-fee direction (s. 6); Rs. 100
   composition cap (s. 7); SHO investigation powers excluding warrantless arrest (s. 8); 3-month /
   Rs. 500 / both penalty for officer's vexatious search/arrest (s. 9); any-Magistrate cognizance
   within 6 months on Collector's/authorised officer's complaint (s. 10).
7. **West Pakistan Tolls on Roads and Bridges Ordinance, 1962 (W.P. Ord. VIII of 1962)** — West
   Pakistan except Tribal Areas extent and notification-only exemptions within the Ordinance itself
   (ss. 1(2), 3; the Ordinance prints no police/military exemption; s. 16 creates a police
   assistance duty only), while the federal Tolls (Army and Air Force) Act, 1901 ss. 1(2), 3
   exempts Army/Air Force personnel and property of its own force from tolls under "any Act,
   Ordinance" in Pakistan; 5-year lease cap
   (s. 7(1)); 3-month Government cancellation notice and 30-day compensation appeal to Commissioner
   (s. 8); 1-month lessee surrender notice (s. 9); 1-year / lease-term compounding caps (s. 10);
   Rs. 200 refusal/evasion fine (s. 13); 6-month / Rs. 500 / both unlawful-levy penalty (s. 14);
   24-hour seizure wait, next non-Sunday/non-holiday afternoon auction, and double-toll + expenses
   release proviso (s. 15); court ouster on compensation/abatement (s. 17).
8. **West Pakistan Foodstuffs (Control) Act, 1958 (W.P. Act XX of 1958)** — West Pakistan except
   Tribal Areas extent, enumerated foodstuffs (`wheat/atta/maida/rawa/suji`, `rice/paddy`, `sugar`)
   and notified orders (ss. 1(2), 2(a), 3); 3-year / uncapped non-excessive fine / both penalty and
   forfeiture with written-reasons opt-out (s. 6(1)); carrier owner liability and mandatory
   conveyance forfeiture without opt-out (s. 6(2)); dangling s. 6(3) reference to non-existent
   s. 3(3); corporate-officer reverse burden (s. 8); 3-year / uncapped fine false-statement offence
   (s. 9); PPC s. 21 public-servant written-report cognizance gate with no summary-trial provision
   (s. 10); order ouster (s. 11(1)); permit/licence reverse burden (s. 12).
9. **Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 (XXVII of 1953)** —
   Karachi Division extent and carve-out of Essential Supplies (Temporary Powers) Act, 1946
   essential commodities (ss. 1(2), 2(b)); maximum-price fixation overriding contracts (ss. 3–4);
   marking, possession ceilings with immediate excess reporting, dealer licensing, directed sales,
   and s. 8 prohibition against withholding sales (ss. 4(2)–8); exclusive storage in registered
   godowns (s. 9(2)); Federal/Provincial Government purchase exemption (s. 11); s. 13 incorporation
   by reference of Hoarding and Black Market Act, 1948 (XXIX of 1948) s. 3 for penalty and
   procedure — compared directly with W.P. Foodstuffs (Control) Act, 1958 in a dedicated theorem.
10. **West Pakistan National Calamities (Prevention and Relief) Act, 1958 (W.P. Act XXXIII of
    1958)** — West Pakistan except Tribal Areas extent, calamity-area declaration, and Relief
    Commissioner CrPC s. 144 powers (ss. 1(2), 3, 3-A); exact 10-clause taxonomy of s. 4(2)
    emergency powers (`(i)–(j)` prior Government approval; `(b)–(i)` reasonable compensation paid
    within 1 year of falling due; `(a),(f),(g),(h)` restricted to declared calamity-affected area);
    requisitioned property return refund `compensation - depreciation` (s. 4(3) proviso); s. 6(1)
    incorporation of PPC s. 188 (as amended by Ord. LXXXVI of 2002: Tier 1 simple ≤ 1 month /
    Rs. 600 / both; Tier 2 either description ≤ 6 months / Rs. 3,000 / both); cognizable and
    summarily triable (s. 6(3)); Gazetted Officer delegation floor (s. 7(1)); rule-set revision
    clock (s. 8(2)); broad court ouster (s. 10).
11. **West Pakistan Prohibition of Opium Smoking Ordinance, 1960 (W.P. Ord. II of 1960)** — West
    Pakistan except tribal Areas extent (extended to Karachi by W.P. Ord. VII of 1964) and
    Sub-Inspector rank floor for excise officers (ss. 1(2), 2(b)); flat single-person prohibition
    (no `≥ 2` assembly requirement and no first/repeat tier, s. 3); strictly ordered 4-tier penalty
    scale (`s. 4` 2 yr / Rs. 2,000 > `s. 6` 1 yr / Rs. 1,000 > `s. 5` Rs. 500 > `s. 7` Rs. 200);
    appliance presumption (s. 8); day/night search warrants from Collector/DM/SDM/1st Class
    Magistrate for ss. 4–6 only (s. 9); warrantless search with prior recorded reasons and written
    Magistrate intimation (s. 10); mandatory bail (s. 13); mandatory appliance confiscation and
    destruction (s. 15); First Class Magistrate exclusivity among Magistrates (s. 16, without
    ousting Sessions/High Court).
12. **Poisons Act, 1919 (XII of 1919)** — whole of Pakistan extent (s. 1(2)); Federal (s. 3
    importation) vs. Provincial (s. 2 sale / s. 4 local-area possession) rule-making split;
    s. 4(2) local-area possession penalty up to 1 year / Rs. 1,000 / both + confiscation; s. 6(1)
    first conviction (3 months / Rs. 500 / both) vs. second or subsequent conviction (6 months —
    NOT 1 year — / Rs. 1,000 / both) + s. 6(2) confiscation; DM/SDM search warrants (s. 7);
    mandatory previous publication of rules (s. 8(2)); good-faith medical/veterinary practitioner
    saving with s. 9(3)(b) exclusion power and s. 9(2) prohibition on Provincial exemptions
    overriding Federal s. 3 import control.

## Cross-statute legal overlays

* **General Clauses Act, 1897 s. 25 + Pakistan Penal Code, 1860 s. 63:** Where a statute prescribes
  fine without an expressed upper sum (West Pakistan Foodstuffs (Control) Act, 1958 ss. 6(1), 6(3),
  9), `SentenceBand.maxFine = none` and `sentenceLawful` requires `fineNotExcessive = true`.
* **Pakistan Penal Code, 1860 s. 188 (as amended by Ord. LXXXVI of 2002, s. 2 & Sch. I):**
  Incorporated by West Pakistan National Calamities (Prevention and Relief) Act, 1958 s. 6(1). The
  tier turns on the harm element of the disobedience: if it "causes or tends to cause" obstruction,
  annoyance or injury (or risk of them) to persons lawfully employed, Tier 1 applies (simple
  imprisonment ≤ 1 month / Rs. 600 / both); if it "causes or tends to cause" danger to human life,
  health or safety, or a riot or affray, Tier 2 applies (either description ≤ 6 months / Rs. 3,000 /
  both). Fines are as printed in the current official PPC PDF.
* **Abolition of the Punishment of Whipping Act, 1996 (VII of 1996) s. 3:** None of the 12 printed
  statutes prescribes whipping, so the 1996 Act has nothing to displace in this module.
* **Limitation Act, 1908 ss. 4, 12, 29(2):** ss. 4 and 12 speak of "the Court", and s. 29(2)
  carries them into a special law's "suit, appeal or application" unless expressly excluded. The
  overlays therefore distinguish the forum (`LimitationForum`) and the proceeding
  (`LimitationProceeding`):
  - *Court proceeding:* the 1-month High Court appeal under Graveyards s. 11 gets the s. 4
    reopening-day saving (only on the exact day the Court re-opens) and the s. 12(2) copying-time
    exclusion (`wpgAppealTimelyOverlay`). The 3-month appeal under J&K s. 3B lies to an authority
    the Federal Government notifies, so its forum is an input.
  - *Executive/departmental appeals and revisions:* Land Control s. 17 (Commissioner), Port
    Authorities s. 5(1) (District Magistrate / Additional District Magistrate), Horse-race Betting
    Tax s. 10(2) (Director, Excise and Taxation; the Act itself prints a copying-time exclusion),
    Tolls s. 8(3) (Commissioner) and J&K s. 3C (revision by the Federal Government). This module
    does not apply Limitation Act ss. 4 and 12(2) to these authorities, so only each special law's
    own clock and printed exclusions count. s. 12(2) would not cover the s. 3C revision in any
    case: it names only appeals, applications for leave to appeal and review applications.
  - The Graveyards s. 6 application goes to the Government and has no overlay.
* **Constitution of the Islamic Republic of Pakistan, 1973, Art. 199:** Six jurisdictional-ouster
  clauses are modeled (Land Control ss. 16–17, Port Authorities s. 9, J&K Property s. 5B(2),
  Tolls s. 17, Foodstuffs s. 11(1), National Calamities s. 10). Each bars ordinary proceedings only
  within its printed subject matter (e.g. Tolls s. 17 reaches only s. 8/9 compensation and
  rent/lease-money abatement, never a criminal trial under ss. 13–14) and leaves High Court
  constitutional writ jurisdiction under Art. 199 unbarred (`ouster_never_bars_art199`,
  `ouster_clauses_preserve_art199_six_modeled`). The printed finality and indemnity clauses are not
  modeled as ousters: Port Authorities ss. 5(2), 10; Opium Smoking s. 17; Tolls s. 8(3); Betting
  Tax s. 10(3); Graveyards s. 11; Land Control s. 19; J&K s. 5B(1); Foodstuffs s. 13; Karachi
  Essential Articles s. 17.

## Territorial & repeal notes from the official PDFs

* **Whole of Pakistan:** Jammu and Kashmir (Administration of Property) Ordinance, 1961 s. 1(2);
  Poisons Act, 1919 s. 1(2) (as substituted by Ord. XXI of 1960 w.e.f. 14 October 1955).
* **All major ports (Ports Act, 1908):** Port Authorities Lands and Buildings (Recovery of
  Possession) Ordinance, 1962 s. 1(2).
* **Karachi Division:** Land Control (Karachi Division) Act, 1952 s. 1(2) (substituted by A.O. 1964
  from "Capital of the Federation"); Karachi Essential Articles (Price Control and Anti-Hoarding)
  Act, 1953 s. 1(2) (substituted by A.O. 1964 from "Federal Territory of Karachi").
* **West Pakistan except Tribal Areas:** Horse-race Betting Tax Act, 1958 (s. 1(2), subs. W.P. Ord.
  VI of 1964, repealing Sind XV of 1938 including Karachi District and Punjab XXX of 1950); Tobacco
  Vend Act, 1958 (s. 1(2), subs. W.P. Act XV of 1964, repealing Bombay II of 1933 including Karachi
  District, Punjab V of 1934, NWFP II of 1938, Bahawalpur, and Baluchistan Reg. II of 1942); Tolls
  on Roads and Bridges Ordinance, 1962 (s. 1(2), subs. W.P. Laws (Adaptation) Order, 1964 w.e.f.
  8 June 1964, repealing Sind III of 1875); Foodstuffs (Control) Act, 1958 (s. 1(2), subs. W.P.
  Ord. VIII of 1963, repealing Bahawalpur Acts of 1947/1948 and W.P. Ord. XI of 1957); National
  Calamities Act, 1958 (s. 1(2), subs. W.P. Act X of 1964, repealing Punjab III of 1952, Khairpur
  1954, and W.P. Ord. XI of 1956); Prohibition of Opium Smoking Ordinance, 1960 (s. 1(2), subs.
  W.P. Ord. VII of 1964 extending to Karachi, repealing Sind XX of 1940, Bahawalpur VII of 1948 in
  part, Baluchistan Reg. IV of 1950, Punjab XIII of 1953/1952, and NWFP IV of 1954). Note: each of
  these West Pakistan Acts continues in the successor Provinces (and ICT under Art. 2 of P.O. 18 of
  1980) subject to post-1970 provincial amendments/repeals not printed in these federal PDFs.
* **Miani Sahib Graveyard, Lahore (+ notified West Pakistan graveyards):** West Pakistan Graveyards
  (Preservation and Maintenance) Act, 1958 s. 1(2).

## Primary-source findings (anomalies, misprints, and divergences verified in the 12 PDFs)

* **Land Control (Karachi Division) Act, 1952:**
  - *A.O. 1964 partial-substitution anomaly:* s. 2(i) is printed only as asterisks, and fn. 2 against
    it (and against the bracketed "Commissioner" in s. 2(ii)) reads literally "Omitted and subs. by
    A.O., 1964"; the omitted clause text is not printed. A.O. 1964 also inserted s. 2(iiia)
    ("Commissioner" means the Commissioner of the Karachi Division) and substituted "Commissioner" in
    ss. 2(vii), 17 (first two occurrences) and 19. **"Administrator" is still printed, and defined
    nowhere in the printed s. 2, in s. 15** (cognizance sanction) and in the second sentence of
    **s. 17** (interim orders pending appeal).
  - *Omission of s. 9(1) from s. 13(b):* s. 13(b) penalizes disobedience of ss. 7, 8, or 11(1) but
    omits s. 9(1) (occupier's vacate notice).
  - *No fixed statutory notice period:* ss. 7, 8, 9, and 11 leave the notice duration to the notice
    itself plus any extension granted by the Authorised Officer.
  - *Default-only imprisonment in s. 13:* imprisonment (simple, ≤ 6 months) is solely *in default*
    of paying the fine (≤ Rs. 1,000), not a standalone substantive sentence.
  - *Drafting/printer slips:* s. 14 cites "the provision of sub-section (1) of sections 262 to 265"
    of CrPC; s. 7 heading prints "un authorized"; s. 1(1) omits parentheses around "Karachi
    Division"; s. 12(1) omits "an" before "Authorised Officer".
* **Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962:**
  - *No fixed statutory notice days* in ss. 3–4 (left to the Port Authority notice / Authorized
    Officer order); *no criminal penalty section* exists in this Ordinance.
  - *Printer/grammar slips:* header prints `ORDINANCE NO. IX OF1962`; s. 2 heading is singular
    `Definition`; s. 9 contains extraneous `to` ("no court shall question ... or to grant an
    injunction, or to make any other order").
* **Jammu and Kashmir (Administration of Property) Ordinance, 1961:**
  - *Partial F.A.O. 1975 update:* long title still reads "Central Government" while body sections
    read "Federal Government".
  - *Printer slips:* s. 3(2) leaves `(hereinafter referred to as the Administrator,` unclosed;
    s. 6(2)(d) prints "any unauthorized construction **or** any property may be demolished or
    dismantled" (contrast s. 3(3)(c): "any unauthorized construction on any such property"); no
    criminal penalty section exists in the Ordinance.
* **West Pakistan Graveyards (Preservation and Maintenance) Act, 1958:**
  - *No statutory Committee member count, term of office, or quorum* is fixed in the Act (s. 3(1)
    leaves member count to Government; s. 19(2)(a)–(b) delegates term, constitution, and procedure
    to rules). There is no separate graveyard-closure section.
* **West Pakistan Horse-race Betting Tax Act, 1958:**
  - *W.P. Ord. X of 1964 self-appeal anomaly:* s. 6 of W.P. Ord. X of 1964 substituted `Director,
    Excise and Taxation` for the first-instance authority in s. 10(1) and s. 10(2)–(3), literally
    making an appeal under s. 10(2) lie **from the Director, Excise and Taxation to the Director,
    Excise and Taxation** (mitigated only partly by s. 2(d) including Additional Director).
  - *No statutory minimum-stake exemption:* ss. 3(1) and 4(1) tax "all moneys paid"; exemptions are
    solely discretionary per race-meeting under s. 9.
* **West Pakistan Tobacco Vend Act, 1958:**
  - *Retail urban areas only, no wholesale regime, no Magistrate-class floor:* s. 3 regulates only
    retail sale in urban areas (exempting growers); s. 10 says "No magistrate" (not "no court
    inferior to a Magistrate of the First Class").
  - *Printer slips:* s. 2(g) prints `nicotiana tobacum`; s. 13(3) prints `PunjabTobacco`.
* **West Pakistan Tolls on Roads and Bridges Ordinance, 1962:**
  - *No police or military exemption printed in the Ordinance itself:* within the Ordinance,
    exemptions exist solely by Government declaration under the s. 3 proviso, and s. 16 merely
    obliges police officers to assist toll-collectors. **The federal Tolls (Army and Air Force)
    Act, 1901 nevertheless applies directly:** it extends to the whole of Pakistan (s. 1(2)), defines
    "public authority" to include a Provincial Government (s. 2(i)), and exempts Army/Air Force
    officers, soldiers, airmen and the other persons and property listed in s. 3(a)–(k) from tolls
    "in passing along or over any turnpike or other road or bridge" otherwise demandable "by virtue
    of any Act, Ordinance, Regulation, order or direction of any legislature or other public
    authority in Pakistan" (s. 3). `trbTollPayable` takes this exemption as an input.
  - *Printer slips:* Preamble prints `WHEARAS`; s. 5 prints `Table of tools` and `tool-gate` (for
    `tolls`/`toll-gate`); s. 9 heading prints `Lease may surrender lease` (for `Lessee`); s. 15
    prints `appointed to superintendent` (for `superintend`).
* **West Pakistan Foodstuffs (Control) Act, 1958:**
  - *Dangling cross-reference in s. 6(3):* penalizes failure to comply with "a direction ... under
    sub-section (3) of section 3", **but s. 3 has only sub-sections (1) and (2)**.
  - *No summary-trial provision:* the Act contains no summary-trial section (unlike Land Control
    s. 14 and National Calamities s. 6(3)).
  - *Header & text misprints:* page 2 omits the Act number (`WEST PAKISTAN ACT No. of 1958`);
    s. 2(b) prints `Government o West Pakistan`.
* **Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953:**
  - *Section numbering & penalty-by-reference:* s. 8 is **prohibition against withholding of
    sales**, NOT a penalty clause; penalty and procedure are in **s. 13**, which prescribes no
    self-contained ceilings, summary trial, or cognizance gate, and instead incorporates **s. 3 and
    all provisions of the Hoarding and Black Market Act, 1948 (XXIX of 1948)** (not present in
    `src-data/pdfs/`).
  - *Printer slips:* cover page prints `ANTL-HOARDING`; p. 2 prints `3rdNovember, 1953`; s. 2(f)
    prints `engaged in the purchases, sale`; s. 3(3) prints `at convenient place`.
* **West Pakistan National Calamities (Prevention and Relief) Act, 1958:**
  - *No statutory revision clock:* s. 8(2) and s. 11(2)(f) delegate the revision limitation period
    to rules; the Act fixes only the **1-year compensation payment clock** (s. 4(2) first proviso).
  - *Printer slips:* s. 4 heading prints `Preventions and relief`; s. 4(2)(b) prints `buldozers`.
* **West Pakistan Prohibition of Opium Smoking Ordinance, 1960:**
  - *No `≥ 2` smoking-assembly requirement and no first/repeat escalation:* repeals the five older
    provincial Acts (Schedule) and prohibits even a single person from smoking/possessing/
    manufacturing opium (ss. 3–4).
  - *Heading/body mismatch in s. 15:* heading reads `Confiscation and destruction of opium and
    things seized`, but the operative text directs confiscation and destruction only of implements,
    apparatus, pipes, and utensils, omitting the word `opium` itself.
  - *Printer slips:* s. 1(2) prints `tribal Areas`; s. 12(2) prints `officerincharge`; Schedule row
    4 lists Year `1953` against short title `The Punjab Prohibition of Opium Smoking Act, 1952`.
* **Poisons Act, 1919:**
  - *Second/subsequent conviction ceiling under s. 6(1)(ii) is **6 months / Rs. 1,000*** (NOT 1
    year / Rs. 1,000; 1 year / Rs. 1,000 is the **s. 4(2)** ceiling for breach of local-area
    possession rules where murder or cattle-poisoning is frequent!).
  - *Printer/footnote slips:* p. 2 footnotes start at `2` and are off by one against body markers
    `2..7`; p. 3 fn. 3 prints `74th October, 1955` (for `14th October, 1955`); p. 4 s. 7(2) prints
    `search of warrants`; p. 4 footnotes are off by one against body markers `1..10`.
-/

namespace Statutes.CivicTaxationFoodControlAndPublicSafety

open Statutes

/-! ### Primary-source PDF paths -/

private def lckPdf : String :=
  "pdfs/administrator89ec1aed8993dc7500a42674b8433a47-d8c0479f78da.pdf"

private def palPdf : String :=
  "pdfs/administratorb27d6e146d5ae6fc96b77e4a81fa3cf6-8014a142403c.pdf"

private def jkPdf : String :=
  "pdfs/administrator1f5f52f7d710ca51c7669f1fb3752d25-e6d3e361dd08.pdf"

private def wpgPdf : String :=
  "pdfs/administratora773b3f359098991e86ea4bea6107da9-157022e74661.pdf"

private def hbtPdf : String :=
  "pdfs/administrator825a1b804141b330dfbd8db6e032e035-7274ddd2eac0.pdf"

private def tvPdf : String :=
  "pdfs/administratord35afe771d2cdbdc59f7ac0de5773f64-27d596f36d15.pdf"

private def trbPdf : String :=
  "pdfs/administratore7acf615fe5dc92211c76b0a82093ade-011b76ac6396.pdf"

/-- Tolls (Army and Air Force) Act, 1901 (II of 1901): federal exemption overriding provincial tolls. -/
private def tolls1901Pdf : String :=
  "pdfs/administrator41dfd979f8bb1b89882ff6f34a5c5b3a-17bb06dca985.pdf"

private def wpfPdf : String :=
  "pdfs/administrator9a225be24ba5cd5a127bbc4de89c0625-10da938197a9.pdf"

private def keaPdf : String :=
  "pdfs/administrator20d3803f6a700fda5191b9a29f11e7ac-d201eb116f98.pdf"

private def ncPdf : String :=
  "pdfs/administratordaf917ee5e11a898de3647febd57d2c0-9b2f5eeec30f.pdf"

private def osPdf : String :=
  "pdfs/administratora24239a77ec91037d3e9fec2afa68540-2cf865293553.pdf"

private def paPdf : String :=
  "pdfs/administrator126e90f09560824ba1b1d42194599446-995a4b01a5ce.pdf"

/-- Overlay primary-source PDFs: PPC 1860, General Clauses Act 1897, Limitation Act 1908,
Constitution of the Islamic Republic of Pakistan 1973. -/
private def ppcPdf : String :=
  "pdfs/administratord5622ea3f15bfa00b17d2cf7770a8434-2e8ffbdbe21c.pdf"

private def gcaPdf : String :=
  "pdfs/administratore8a332cad1093952d0ecb86288b38c75-ded5b433181b.pdf"

private def limPdf : String :=
  "pdfs/administrator3294e35255f255ea96b3356091fb4844-99f2a0fee4ac.pdf"

private def constPdf : String :=
  "pdfs/administrator9d8e2ecc414c6d3371ac41114b61a2c4-ef05ae93ff67.pdf"

/-! ## 0. Shared Zero-Axiom Primitives and Cross-Statute Legal Overlays -/

private theorem z_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a
  · exact Bool.noConfusion h
  · rfl

private theorem z_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a
  · exact Bool.noConfusion h
  · exact h

private theorem z_and_intro {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

private theorem z_and_false_right (a : Bool) : (a && false) = false := by
  cases a <;> rfl

private theorem z_or_intro_right (a : Bool) {b : Bool} (hb : b = true) : (a || b) = true := by
  cases a <;> rw [hb] <;> rfl

private theorem z_le_add_right (a b : Nat) : a ≤ a + b := by
  induction b with
  | zero => exact Nat.le_refl a
  | succ b ih => exact Nat.le_trans ih (Nat.le_succ (a + b))

private theorem z_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | succ k ih =>
    rw [z_add_mul k 1 a, z_add_mul k 1 b, Nat.one_mul, Nat.one_mul]
    exact Nat.add_le_add ih h

private theorem z_mul_le_mul_right {a b : Nat} (h : a ≤ b) (k : Nat) : a * k ≤ b * k := by
  rw [Nat.mul_comm a k, Nat.mul_comm b k]
  exact z_mul_le_mul_left k h

private theorem z_sub_zero_of_le {a b : Nat} (h : a ≤ b) : a - b = 0 := by
  induction a generalizing b with
  | zero => exact Nat.zero_sub b
  | succ a ih =>
    cases b with
    | zero => exact absurd h (Nat.not_succ_le_zero a)
    | succ b =>
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih (Nat.le_of_succ_le_succ h)

private theorem z_pos_of_le_pos {a b : Nat} (ha : 0 < a) (hab : a ≤ b) : 0 < b :=
  Nat.lt_of_lt_of_le ha hab

private theorem z_sub_lt_self {a : Nat} (ha : 0 < a) : a - 1 < a :=
  Nat.sub_lt ha Nat.zero_lt_one

/-! ### Clocks (inclusive windows, copying-time exclusion, minimum lead) and Limitation Act Overlay -/

/-- Inclusive clock: `action` falls within `limit` whole units of `trigger` iff
`trigger ≤ action ≤ trigger + limit`. -/
def withinWindow (trigger action limit : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit)

/-- An action strictly before its trigger is never timely. -/
theorem withinWindow_before_trigger {t a limit : Nat} (hlt : a < t) :
    withinWindow t a limit = false := by
  show (decide (t ≤ a) && decide (a ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- Exact inclusive window boundary: `t + limit` is timely and `t + limit + 1` is late. -/
theorem withinWindow_boundary (t limit : Nat) :
    withinWindow t (t + limit) limit = true ∧
    withinWindow t (t + limit + 1) limit = false := by
  refine ⟨z_and_intro (decide_eq_true (z_le_add_right t limit))
            (decide_eq_true (Nat.le_refl (t + limit))), ?_⟩
  show (decide (t ≤ t + limit + 1) && decide (t + limit + 1 ≤ t + limit)) = false
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (t + limit))), z_and_false_right]

/-- Acting earlier (while still on or after the trigger) preserves timeliness. -/
theorem withinWindow_earlier {t a₁ a₂ limit : Nat} (ht : t ≤ a₁) (hle : a₁ ≤ a₂)
    (h : withinWindow t a₂ limit = true) : withinWindow t a₁ limit = true :=
  z_and_intro (decide_eq_true ht)
    (decide_eq_true (Nat.le_trans hle (of_decide_eq_true (z_and_right h))))

/-- Inclusive clock with excluded time (e.g., copying time under Limitation Act s. 12(2) or
Horse-race Betting Tax Act s. 10(2)): `trigger ≤ action ≤ trigger + limit + excluded`. -/
def withinWindowExcluding (trigger action limit excluded : Nat) : Bool :=
  decide (trigger ≤ action) && decide (action ≤ trigger + limit + excluded)

/-- Excluding non-negative copying days never turns a timely filing into an untimely one. -/
theorem withinWindowExcluding_mono {t a limit e1 e2 : Nat} (he : e1 ≤ e2)
    (h : withinWindowExcluding t a limit e1 = true) :
    withinWindowExcluding t a limit e2 = true :=
  z_and_intro (z_and_left h)
    (decide_eq_true (Nat.le_trans (of_decide_eq_true (z_and_right h))
      (Nat.add_le_add_left he (t + limit))))

/-- Exact boundary with excluded days: `t + limit + excluded` is timely; one day later is late. -/
theorem withinWindowExcluding_boundary (t limit excluded : Nat) :
    withinWindowExcluding t (t + limit + excluded) limit excluded = true ∧
    withinWindowExcluding t (t + limit + excluded + 1) limit excluded = false := by
  have hle : t ≤ t + limit + excluded :=
    Nat.le_trans (z_le_add_right t limit) (z_le_add_right (t + limit) excluded)
  refine ⟨z_and_intro (decide_eq_true hle)
            (decide_eq_true (Nat.le_refl (t + limit + excluded))), ?_⟩
  show (decide (t ≤ t + limit + excluded + 1) &&
        decide (t + limit + excluded + 1 ≤ t + limit + excluded)) = false
  rw [decide_eq_false (Nat.not_le_of_gt (Nat.lt_succ_self (t + limit + excluded))),
      z_and_false_right]

/-- Minimum lead: `action` occurs at least `gap` whole units after `trigger`
(`trigger + gap ≤ action`). -/
def atLeastAfter (trigger action gap : Nat) : Bool :=
  decide (trigger + gap ≤ action)

/-- Exact minimum-lead boundary when `gap > 0`: `t + gap` satisfies the lead and `t + gap - 1`
does not. -/
theorem atLeastAfter_boundary (t g : Nat) (hg : 0 < g) :
    atLeastAfter t (t + g) g = true ∧ atLeastAfter t (t + g - 1) g = false := by
  refine ⟨decide_eq_true (Nat.le_refl (t + g)), ?_⟩
  apply decide_eq_false
  intro hle
  have hpos : 0 < t + g := z_pos_of_le_pos hg (Nat.le_add_left g t)
  exact Nat.lt_irrefl (t + g) (Nat.lt_of_le_of_lt hle (z_sub_lt_self hpos))

/-- Verbatim text: Limitation Act, 1908 s. 4 (court closed when period expires). -/
def limS4Text : StatutoryText :=
  { act      := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 4"
    pdfFile  := limPdf
    pdfPage  := 4
    verbatim := "Where the period of limitation prescribed for any suit, appeal or application expires on a day when the Court is closed, the suit, appeal or application may be instituted, preferred or made on the day that the Court re-opens." }

/-- Verbatim text: Limitation Act, 1908 s. 12(1)–(2) (exclusion of starting day and copying time). -/
def limS12Text : StatutoryText :=
  { act      := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 12(1)–(2)"
    pdfFile  := limPdf
    pdfPage  := 7
    verbatim := "In computing the period of limitation prescribed for any suit, appeal or application, the day from which such period is to be reckoned shall be excluded. (2) In computing the period of limitation prescribed for an appeal, an application for leave to appeal and an application for a review of judgment, the day on which the judgment complained of was pronounced, and the time requisite for obtaining a copy of the decree, sentence or order appealed from or sought to be reviewed, shall be excluded." }

/-- Verbatim text: Limitation Act, 1908 s. 29(2) (application of ss. 4 and 12 to special/local laws). -/
def limS29Text : StatutoryText :=
  { act      := "Limitation Act, 1908 (IX of 1908)"
    citation := "s. 29(2)"
    pdfFile  := limPdf
    pdfPage  := 13
    verbatim := "Where any special or local law prescribes for any suit, appeal or application a period of limitation different from the period prescribed therefor by the first schedule | (a) the provisions contained in section 4, sections 9 to 18, and section 22 shall apply only in so far as, and to the extent to which, they are not expressly excluded by such special or local law" }

/-- Forum before which a special-law appeal or revision lies. Limitation Act, 1908 ss. 4 and 12
speak of "the Court", and s. 29(2) carries them into a special law's "suit, appeal or
application". `court`: a Court, such as the High Court hearing an appeal under Graveyards Act
s. 11. `executiveAuthority`: an executive or departmental authority such as the Commissioner, the
District Magistrate / Additional District Magistrate, the Director, Excise and Taxation, or the
Federal Government. This module does NOT apply Limitation Act ss. 4 and 12(2) to an
`executiveAuthority`; only the special law's own clock and any exclusion it prints count (e.g.
Horse-race Betting Tax Act s. 10(2)). -/
inductive LimitationForum where
  | court
  | executiveAuthority
  deriving Repr

/-- Kind of proceeding. Limitation Act s. 12(2) excludes copying time only for "an appeal, an
application for leave to appeal and an application for a review of judgment"; it does NOT cover a
revision. (Leave and review applications do not arise in this module.) -/
inductive LimitationProceeding where
  | appeal
  | revision
  deriving Repr

/-- Limitation Act s. 4 applies only before a Court. -/
def limS4Applies : LimitationForum → Bool
  | .court => true
  | .executiveAuthority => false

/-- Days excluded under Limitation Act s. 12(2): the copying time, only for an appeal before a
Court; zero for a revision or before an executive authority. -/
def limCopyingTimeExcluded : LimitationForum → LimitationProceeding → Nat → Nat
  | .court, .appeal, copyingDays => copyingDays
  | .court, .revision, _ => 0
  | .executiveAuthority, _, _ => 0

/-- Limitation Act s. 4 on a day-number clock. If the period expires on `expiryDay` while the Court
is closed (`courtClosedOnExpiry`), a filing is saved only when made "on the day that the Court
re-opens". `courtReopeningDay = some r` gives that day, the Court's first open day after expiry, so
it must satisfy `expiryDay < r`, and the filing must be made on exactly day `r`. With `none` (no
reopening day supplied) nothing is saved. -/
def limS4ReopenSaves (expiryDay action : Nat) (courtClosedOnExpiry : Bool)
    (courtReopeningDay : Option Nat) : Bool :=
  match courtReopeningDay with
  | none => false
  | some r => courtClosedOnExpiry && decide (expiryDay < r) && decide (action = r)

/-- Special-law day clock with the Limitation Act, 1908 ss. 4, 12, 29(2) overlay. The filing must
be on or after `trigger`, and either:
(i) on or before the expiry day `trigger + limit + excluded`, where `excluded` is the s. 12(2)
    copying time (counted only for an appeal before a Court; `limCopyingTimeExcluded`); or
(ii) before a Court only, the Court was closed on the expiry day and the filing is made on exactly
    the day it re-opens (s. 4; `limS4ReopenSaves`).
The trigger day itself is excluded because the window ends at `trigger + limit` (s. 12(1)). -/
def withinSpecialLimitation (forum : LimitationForum) (kind : LimitationProceeding)
    (trigger action limit copyingDays : Nat) (courtClosedOnExpiry : Bool)
    (courtReopeningDay : Option Nat) : Bool :=
  decide (trigger ≤ action) &&
    (decide (action ≤ trigger + limit + limCopyingTimeExcluded forum kind copyingDays) ||
      (limS4Applies forum &&
        limS4ReopenSaves (trigger + limit + limCopyingTimeExcluded forum kind copyingDays) action
          courtClosedOnExpiry courtReopeningDay))

private theorem z_or_false (b : Bool) : (b || false) = b := by
  cases b <;> rfl

/-- Filing strictly before the trigger is never cured, not even by the Limitation Act s. 4
reopening-day rule. -/
theorem withinSpecialLimitation_before_trigger (forum : LimitationForum)
    (kind : LimitationProceeding) {t a limit c : Nat} (hlt : a < t) (closed : Bool)
    (reopen : Option Nat) :
    withinSpecialLimitation forum kind t a limit c closed reopen = false := by
  show (decide (t ≤ a) && _) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlt)]
  rfl

/-- Limitation Act s. 4 + s. 29(2): when an appeal's clock (with s. 12(2) copying time) expires on
a day the Court is closed, a filing on the day the Court re-opens is timely. -/
theorem withinSpecialLimitation_reopen_saves {t limit c r : Nat} (ht : t ≤ r)
    (hr : t + limit + c < r) :
    withinSpecialLimitation .court .appeal t r limit c true (some r) = true := by
  show (decide (t ≤ r) && (decide (r ≤ t + limit + c) ||
      (true && (true && decide (t + limit + c < r) && decide (r = r))))) = true
  rw [decide_eq_true ht, decide_eq_true hr, decide_eq_true (rfl : r = r)]
  exact z_or_intro_right _ rfl

/-- s. 4 saves a late filing ONLY on the reopening day itself: any filing after expiry on a day
other than the reopening day `r` is late, whether or not the Court was closed on expiry. -/
theorem withinSpecialLimitation_reopen_only_that_day {t a limit c r : Nat}
    (hlate : t + limit + c < a) (hne : a ≠ r) (closed : Bool) :
    withinSpecialLimitation .court .appeal t a limit c closed (some r) = false := by
  show (decide (t ≤ a) && (decide (a ≤ t + limit + c) ||
      (true && (closed && decide (t + limit + c < r) && decide (a = r))))) = false
  rw [decide_eq_false (Nat.not_le_of_gt hlate), decide_eq_false hne, z_and_false_right]
  exact z_and_false_right _

/-- Concrete s. 4 check (15-day appeal, 30 copying days, so the period expires on day 45 while the
Court is closed and the Court re-opens on day 46): day 46 is saved, while day 47 and a filing
1,000 days late (day 1045) are rejected. Without a reopening day nothing is saved. -/
theorem withinSpecialLimitation_reopen_examples :
    withinSpecialLimitation .court .appeal 0 45 15 30 false none = true ∧
    withinSpecialLimitation .court .appeal 0 46 15 30 true (some 46) = true ∧
    withinSpecialLimitation .court .appeal 0 47 15 30 true (some 46) = false ∧
    withinSpecialLimitation .court .appeal 0 1045 15 30 true (some 46) = false ∧
    withinSpecialLimitation .court .appeal 0 46 15 30 true none = false ∧
    withinSpecialLimitation .court .appeal 0 46 15 30 false (some 46) = false := by
  decide +kernel

/-- Before an executive authority, Limitation Act ss. 4 and 12(2) are not applied: the overlay
reduces to the bare special-law window, whatever copying time or closure is supplied. -/
theorem withinSpecialLimitation_executive_is_bare (kind : LimitationProceeding)
    (t a limit c : Nat) (closed : Bool) (reopen : Option Nat) :
    withinSpecialLimitation .executiveAuthority kind t a limit c closed reopen =
      withinWindow t a limit := by
  cases kind <;>
  · show (decide (t ≤ a) && (decide (a ≤ t + limit) || false)) =
        (decide (t ≤ a) && decide (a ≤ t + limit))
    rw [z_or_false]

/-- Limitation Act s. 12(2) does not cover revisions: copying time never extends a revision clock,
even before a Court. -/
theorem withinSpecialLimitation_revision_ignores_copying (t a limit c : Nat) (closed : Bool)
    (reopen : Option Nat) :
    withinSpecialLimitation .court .revision t a limit c closed reopen =
      withinSpecialLimitation .court .revision t a limit 0 closed reopen := rfl

/-! ### Validated Gregorian Dates for Calendar-Month and Calendar-Year Clocks -/

structure Date where
  y : Nat
  m : Nat
  d : Nat
  deriving Repr

def isLeapYear (y : Nat) : Bool :=
  (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 1 => 31 | 2 => if isLeapYear y then 29 else 28 | 3 => 31 | 4 => 30 | 5 => 31 | 6 => 30
  | 7 => 31 | 8 => 31 | 9 => 30 | 10 => 31 | 11 => 30 | 12 => 31 | _ => 0

/-- Valid Gregorian date: `1 ≤ m ≤ 12` and `1 ≤ d ≤ daysInMonth y m`. -/
def Date.valid (x : Date) : Bool :=
  decide (1 ≤ x.m) && decide (x.m ≤ 12) && decide (1 ≤ x.d) && decide (x.d ≤ daysInMonth x.y x.m)

/-- Chronological comparison key on valid dates. -/
def Date.key (x : Date) : Nat := x.y * 10000 + x.m * 100 + x.d

def Date.le (a b : Date) : Bool := decide (a.key ≤ b.key)

def Date.lt (a b : Date) : Bool := decide (a.key < b.key)

/-- Corresponding date `k` calendar months later, clamped to month end (e.g., 31 January + 1 month
= 28/29 February; 29 February 2024 + 12 months = 28 February 2025). -/
def Date.addMonths (x : Date) (k : Nat) : Date :=
  let total := x.m - 1 + k
  let ny := x.y + total / 12
  let nm := total % 12 + 1
  { y := ny, m := nm, d := min x.d (daysInMonth ny nm) }

/-- Inclusive calendar-month clock on validated Gregorian dates (`trigger ≤ action ≤ trigger + k`
months, reflecting Limitation Act s. 12(1) corresponding-date reckoning). -/
def withinCalendarMonths (trigger action : Date) (months : Nat) : Bool :=
  trigger.valid && action.valid && trigger.le action && action.le (trigger.addMonths months)

/-- The next calendar day (meaningful on valid dates). -/
def Date.nextDay (x : Date) : Date :=
  if x.d < daysInMonth x.y x.m then { y := x.y, m := x.m, d := x.d + 1 }
  else if x.m < 12 then { y := x.y, m := x.m + 1, d := 1 }
  else { y := x.y + 1, m := 1, d := 1 }

/-- The date `n` days later (e.g., to add Limitation Act s. 12(2) copying days to a calendar-month
expiry). -/
def Date.addDays (x : Date) : Nat → Date
  | 0 => x
  | n + 1 => x.nextDay.addDays n

/-- Limitation Act s. 4 on validated dates: saved only if the Court was closed on `expiry`, the
supplied reopening date `r` is a valid date after `expiry`, and the filing is made on exactly `r`. -/
def limS4ReopenSavesDate (expiry action : Date) (courtClosedOnExpiry : Bool)
    (courtReopeningDate : Option Date) : Bool :=
  match courtReopeningDate with
  | none => false
  | some r => courtClosedOnExpiry && r.valid && expiry.lt r && decide (action.key = r.key)

/-- Calendar-month special-law clock with the Limitation Act ss. 4, 12(2), 29(2) overlay on
validated dates. The expiry date is the corresponding date `months` later, plus the s. 12(2)
copying days (counted only for an appeal before a Court). Before a Court, a filing after expiry is
also saved on exactly the day the Court re-opens when it was closed on the expiry date (s. 4). -/
def withinCalendarMonthsOverlay (forum : LimitationForum) (kind : LimitationProceeding)
    (trigger action : Date) (months copyingDays : Nat) (courtClosedOnExpiry : Bool)
    (courtReopeningDate : Option Date) : Bool :=
  trigger.valid && action.valid && trigger.le action &&
    (action.le ((trigger.addMonths months).addDays
        (limCopyingTimeExcluded forum kind copyingDays)) ||
      (limS4Applies forum &&
        limS4ReopenSavesDate
          ((trigger.addMonths months).addDays (limCopyingTimeExcluded forum kind copyingDays))
          action courtClosedOnExpiry courtReopeningDate))

/-- "On the expiration of" a notice of `months` calendar months (Tolls Ordinance ss. 8(1), 9).
Reading chosen: the notice day is excluded, the period ends at the close of the corresponding date
`months` later, and the period has expired only from the next day. So the act is permitted only on
a date strictly after the corresponding date (e.g., notice 10 January + 3 months: 11 April at the
earliest). Invalid dates are rejected. -/
def afterExpirationOfCalendarMonths (notice action : Date) (months : Nat) : Bool :=
  notice.valid && action.valid && (notice.addMonths months).lt action

/-- Gregorian date sanity checks: leap years, impossible dates rejected, month-end clamping. -/
theorem date_calendar_checks :
    (Date.valid ⟨1947, 8, 15⟩ = true) ∧ (Date.valid ⟨1958, 4, 1⟩ = true) ∧
    (Date.valid ⟨2024, 2, 29⟩ = true) ∧ (Date.valid ⟨1900, 2, 29⟩ = false) ∧
    (Date.valid ⟨2025, 4, 31⟩ = false) ∧
    ((Date.addMonths ⟨2024, 1, 31⟩ 1).key = 20240229) ∧
    ((Date.addMonths ⟨2023, 1, 31⟩ 1).key = 20230228) ∧
    ((Date.addMonths ⟨2024, 2, 29⟩ 12).key = 20250228) ∧
    ((Date.addDays ⟨2025, 2, 28⟩ 10).key = 20250310) ∧
    ((Date.addDays ⟨2024, 12, 31⟩ 1).key = 20250101) ∧
    ((Date.addDays ⟨2024, 2, 28⟩ 1).key = 20240229) := by
  decide +kernel

/-- An invalid trigger or action date is always rejected by `withinCalendarMonths`. -/
theorem withinCalendarMonths_rejects_invalid (t a : Date) (k : Nat)
    (h : t.valid = false ∨ a.valid = false) :
    withinCalendarMonths t a k = false := by
  unfold withinCalendarMonths
  cases h with
  | inl ht => rw [ht]; rfl
  | inr ha =>
    rw [ha, z_and_false_right]; rfl

/-! ### Sentencing Bands and General Clauses Act s. 25 + PPC s. 63 Overlay -/

/-- Verbatim text: General Clauses Act, 1897 s. 25 (applies PPC ss. 63–70 to fines under all Acts). -/
def gcaS25Text : StatutoryText :=
  { act      := "General Clauses Act, 1897 (X of 1897)"
    citation := "s. 25"
    pdfFile  := gcaPdf
    pdfPage  := 22
    verbatim := "Sections 63 to 70 of the Pakistan Penal Code | shall apply to all fines imposed under any Act Regulation, rule or bye-law unless the Act, Regulation, rule or bye-law contains an express provision to the contrary." }

/-- Verbatim text: Pakistan Penal Code, 1860 s. 63 (uncapped fines are unlimited but not excessive). -/
def ppcS63Text : StatutoryText :=
  { act      := "Pakistan Penal Code, 1860 (XLV of 1860)"
    citation := "s. 63"
    pdfFile  := ppcPdf
    pdfPage  := 41
    verbatim := "Where no sum is expressed to which a fine may extend, the amount of fine to which the offender is liable is unlimited, but shall not be excessive." }

inductive ImprisonmentKind where
  | simple
  | rigorous
  deriving Repr

/-- Description of imprisonment authorised by a section: `eitherDescription` (explicit "of either
description" or "simple or rigorous"), `simpleOnly`, `rigorousOnly`, or `unstated` (section says
only "imprisonment", admitting either description). -/
inductive PrisonDescription where
  | eitherDescription
  | simpleOnly
  | rigorousOnly
  | unstated
  deriving Repr

/-- How imprisonment and fine combine in a statutory penalty clause. -/
inductive SentenceMode where
  | both
  | eitherOrBoth
  | eitherOnly
  | fineOnly
  | imprisonmentOnly
  deriving Repr

inductive TermUnit where
  | months
  | years
  deriving Repr

/-- Maximum sentence band; `maxFine = none` denotes an uncapped fine governed by General Clauses
Act, 1897 s. 25 read with PPC s. 63 (unlimited, but shall not be excessive). -/
structure SentenceBand where
  unit        : TermUnit
  maxTerm     : Nat
  maxFine     : Option Nat
  description : PrisonDescription
  mode        : SentenceMode
  deriving Repr

def kindOk (d : PrisonDescription) (k : ImprisonmentKind) : Bool :=
  match d, k with
  | .simpleOnly, .rigorous => false
  | .rigorousOnly, .simple => false
  | _, _ => true

def termOk (b : SentenceBand) (term : Nat) (k : ImprisonmentKind) : Bool :=
  decide (0 < term) && decide (term ≤ b.maxTerm) && kindOk b.description k

/-- Positive fine within any expressed cap; if `maxFine = none`, requires `fineNotExcessive = true`
per General Clauses Act, 1897 s. 25 + PPC s. 63. -/
def fineOk (b : SentenceBand) (fine : Nat) (fineNotExcessive : Bool) : Bool :=
  decide (0 < fine) &&
    match b.maxFine with
    | none => fineNotExcessive
    | some cap => decide (fine ≤ cap)

/-- Lawfulness of a concrete substantive sentence `(term, kind, fine)` under band `b`.
A `0` component denotes omission of that component. -/
def sentenceLawful (b : SentenceBand) (term : Nat) (k : ImprisonmentKind) (fine : Nat)
    (fineNotExcessive : Bool) : Bool :=
  match b.mode with
  | .both => termOk b term k && fineOk b fine fineNotExcessive
  | .eitherOrBoth =>
      (termOk b term k && decide (fine = 0)) ||
      (decide (term = 0) && fineOk b fine fineNotExcessive) ||
      (termOk b term k && fineOk b fine fineNotExcessive)
  | .eitherOnly =>
      (termOk b term k && decide (fine = 0)) ||
      (decide (term = 0) && fineOk b fine fineNotExcessive)
  | .fineOnly => decide (term = 0) && fineOk b fine fineNotExcessive
  | .imprisonmentOnly => termOk b term k && decide (fine = 0)

/-- Zero sentence `(0, 0)` is rejected across every statutory band and mode. -/
theorem sentenceLawful_rejects_zero (b : SentenceBand) (k : ImprisonmentKind) (e : Bool) :
    sentenceLawful b 0 k 0 e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases m <;> rfl

/-- In conjunctive `both` mode, omitting either fine or imprisonment is rejected. -/
theorem sentenceLawful_both_requires_both (b : SentenceBand) (hm : b.mode = .both)
    (t f : Nat) (k : ImprisonmentKind) (e : Bool) :
    sentenceLawful b t k 0 e = false ∧ sentenceLawful b 0 k f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hm
  exact ⟨by show (termOk _ t k && fineOk _ 0 e) = false; exact z_and_false_right _, rfl⟩

/-- In `fineOnly` mode, any positive prison term is rejected. -/
theorem sentenceLawful_fineOnly_no_prison (b : SentenceBand) (hm : b.mode = .fineOnly)
    {t : Nat} (ht : 0 < t) (k : ImprisonmentKind) (f : Nat) (e : Bool) :
    sentenceLawful b t k f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hm
  show (decide (t = 0) && fineOk _ f e) = false
  rw [decide_eq_false (fun h : t = 0 => Nat.lt_irrefl 0 (h ▸ ht))]
  rfl

/-- Under GCA s. 25 + PPC s. 63, an uncapped fine (`maxFine = none`) is never accepted if
`fineNotExcessive = false`. -/
theorem sentenceLawful_uncapped_requires_nonexcessive (b : SentenceBand) (hf : b.maxFine = none)
    (t : Nat) (k : ImprisonmentKind) {f : Nat} (hpos : 0 < f) :
    sentenceLawful b t k f false = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hf
  have hfine : fineOk ⟨u, mt, none, d, m⟩ f false = false := by
    show (decide (0 < f) && false) = false
    exact z_and_false_right _
  have hfnz : decide (f = 0) = false :=
    decide_eq_false (fun h : f = 0 => Nat.lt_irrefl 0 (h ▸ hpos))
  cases m
  · show (termOk _ t k && fineOk _ f false) = false
    rw [hfine, z_and_false_right]
  · show ((termOk _ t k && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f false) ||
          (termOk _ t k && fineOk _ f false)) = false
    rw [hfnz, hfine, z_and_false_right, z_and_false_right]; rfl
  · show ((termOk _ t k && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f false)) = false
    rw [hfnz, hfine, z_and_false_right, z_and_false_right]; rfl
  · show (decide (t = 0) && fineOk _ f false) = false
    rw [hfine, z_and_false_right]
  · show (termOk _ t k && decide (f = 0)) = false
    rw [hfnz, z_and_false_right]

/-- A `simpleOnly` band rejects rigorous imprisonment whenever `term > 0`. -/
theorem sentenceLawful_simpleOnly_rejects_rigorous (b : SentenceBand)
    (hd : b.description = .simpleOnly) {t : Nat} (ht : 0 < t) (f : Nat) (e : Bool) :
    sentenceLawful b t .rigorous f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hd
  have hterm : termOk ⟨u, mt, mf, .simpleOnly, m⟩ t .rigorous = false := by
    show (decide (0 < t) && decide (t ≤ mt) && false) = false
    exact z_and_false_right _
  have htnz : decide (t = 0) = false :=
    decide_eq_false (fun h : t = 0 => Nat.lt_irrefl 0 (h ▸ ht))
  cases m
  · show (termOk _ t .rigorous && fineOk _ f e) = false
    rw [hterm]; rfl
  · show ((termOk _ t .rigorous && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f e) ||
          (termOk _ t .rigorous && fineOk _ f e)) = false
    rw [hterm, htnz]; rfl
  · show ((termOk _ t .rigorous && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f e)) = false
    rw [hterm, htnz]; rfl
  · show (decide (t = 0) && fineOk _ f e) = false
    rw [htnz]; rfl
  · show (termOk _ t .rigorous && decide (f = 0)) = false
    rw [hterm]; rfl

/-- In `eitherOnly` mode ("or" without "or both"), combining a positive prison term with a
positive fine is rejected. -/
theorem sentenceLawful_eitherOnly_no_both (b : SentenceBand) (hm : b.mode = .eitherOnly)
    {t f : Nat} (ht : 0 < t) (hf : 0 < f) (k : ImprisonmentKind) (e : Bool) :
    sentenceLawful b t k f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hm
  have htnz : decide (t = 0) = false :=
    decide_eq_false (fun h : t = 0 => Nat.lt_irrefl 0 (h ▸ ht))
  have hfnz : decide (f = 0) = false :=
    decide_eq_false (fun h : f = 0 => Nat.lt_irrefl 0 (h ▸ hf))
  show ((termOk _ t k && decide (f = 0)) || (decide (t = 0) && fineOk _ f e)) = false
  rw [hfnz, htnz, z_and_false_right]; rfl

/-- A `rigorousOnly` band rejects simple imprisonment whenever `term > 0`. -/
theorem sentenceLawful_rigorousOnly_rejects_simple (b : SentenceBand)
    (hd : b.description = .rigorousOnly) {t : Nat} (ht : 0 < t) (f : Nat) (e : Bool) :
    sentenceLawful b t .simple f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hd
  have hterm : termOk ⟨u, mt, mf, .rigorousOnly, m⟩ t .simple = false := by
    show (decide (0 < t) && decide (t ≤ mt) && false) = false
    exact z_and_false_right _
  have htnz : decide (t = 0) = false :=
    decide_eq_false (fun h : t = 0 => Nat.lt_irrefl 0 (h ▸ ht))
  cases m
  · show (termOk _ t .simple && fineOk _ f e) = false; rw [hterm]; rfl
  · show ((termOk _ t .simple && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f e) ||
          (termOk _ t .simple && fineOk _ f e)) = false
    rw [hterm, htnz]; rfl
  · show ((termOk _ t .simple && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f e)) = false
    rw [hterm, htnz]; rfl
  · show (decide (t = 0) && fineOk _ f e) = false; rw [htnz]; rfl
  · show (termOk _ t .simple && decide (f = 0)) = false; rw [hterm]; rfl

/-- Any sentence exceeding a band's expressed fine ceiling is rejected. -/
theorem sentenceLawful_respects_fine_cap (b : SentenceBand) {cap f : Nat}
    (hf : b.maxFine = some cap) (hgt : cap < f) (t : Nat) (k : ImprisonmentKind) (e : Bool) :
    sentenceLawful b t k f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  cases hf
  have hfine : fineOk ⟨u, mt, some cap, d, m⟩ f e = false := by
    show (decide (0 < f) && decide (f ≤ cap)) = false
    rw [decide_eq_false (Nat.not_le_of_gt hgt), z_and_false_right]
  have hpos : 0 < f := Nat.lt_of_le_of_lt (Nat.zero_le cap) hgt
  have hfnz : decide (f = 0) = false :=
    decide_eq_false (fun h : f = 0 => Nat.lt_irrefl 0 (h ▸ hpos))
  cases m
  · show (termOk _ t k && fineOk _ f e) = false; rw [hfine, z_and_false_right]
  · show ((termOk _ t k && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f e) ||
          (termOk _ t k && fineOk _ f e)) = false
    rw [hfnz, hfine, z_and_false_right, z_and_false_right]; rfl
  · show ((termOk _ t k && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f e)) = false
    rw [hfnz, hfine, z_and_false_right, z_and_false_right]; rfl
  · show (decide (t = 0) && fineOk _ f e) = false; rw [hfine, z_and_false_right]
  · show (termOk _ t k && decide (f = 0)) = false; rw [hfnz, z_and_false_right]

/-- Any sentence exceeding a band's maximum imprisonment term is rejected. -/
theorem sentenceLawful_respects_term_cap (b : SentenceBand) {t : Nat}
    (hgt : b.maxTerm < t) (k : ImprisonmentKind) (f : Nat) (e : Bool) :
    sentenceLawful b t k f e = false := by
  obtain ⟨u, mt, mf, d, m⟩ := b
  have hterm : termOk ⟨u, mt, mf, d, m⟩ t k = false := by
    show (decide (0 < t) && decide (t ≤ mt) && kindOk d k) = false
    rw [decide_eq_false (Nat.not_le_of_gt hgt), z_and_false_right]; rfl
  have hpos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le mt) hgt
  have htnz : decide (t = 0) = false :=
    decide_eq_false (fun h : t = 0 => Nat.lt_irrefl 0 (h ▸ hpos))
  cases m
  · show (termOk _ t k && fineOk _ f e) = false; rw [hterm]; rfl
  · show ((termOk _ t k && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f e) ||
          (termOk _ t k && fineOk _ f e)) = false
    rw [hterm, htnz]; rfl
  · show ((termOk _ t k && decide (f = 0)) ||
          (decide (t = 0) && fineOk _ f e)) = false
    rw [hterm, htnz]; rfl
  · show (decide (t = 0) && fineOk _ f e) = false; rw [htnz]; rfl
  · show (termOk _ t k && decide (f = 0)) = false; rw [hterm]; rfl

/-! ### Statutory Ouster Clauses and Constitution of Pakistan, 1973, Art. 199 Overlay -/

/-- Verbatim text: Constitution of the Islamic Republic of Pakistan, 1973, Art. 199(1)(a)
(constitutional writ jurisdiction of the High Court). -/
def constArt199Text : StatutoryText :=
  { act      := "Constitution of the Islamic Republic of Pakistan, 1973"
    citation := "Art. 199(1)(a)"
    pdfFile  := constPdf
    pdfPage  := 94
    verbatim := "Subject to the Constitution, a High Court may, if it is satisfied that no other adequate remedy is provided by law,__ | declaring that any act done or proceeding taken within the territorial jurisdiction of the Court by a person performing functions in connection with the affairs of the Federation, a Province or a local authority has been done or taken without lawful authority and is of no legal effect" }

inductive JudicialForum where
  | ordinaryCivilCourt
  | ordinaryCriminalCourt
  | highCourtArt199Writ
  deriving Repr

/-- Whether an ordinary statutory ouster clause bars a challenge in `forum`:
ordinary statutory proceedings barred by the Act's ouster (`statutoryBarsOrdinary = true`) are
barred, but High Court constitutional writ jurisdiction under Art. 199 is never ousted by
sub-constitutional legislation. -/
def ousterBarsForum (statutoryBarsOrdinary : Bool) (forum : JudicialForum) : Bool :=
  match forum with
  | .highCourtArt199Writ => false
  | .ordinaryCivilCourt => statutoryBarsOrdinary
  | .ordinaryCriminalCourt => statutoryBarsOrdinary

/-- No ordinary statutory ouster clause can bar High Court writ jurisdiction under Art. 199. -/
theorem ouster_never_bars_art199 (b : Bool) :
    ousterBarsForum b .highCourtArt199Writ = false := rfl

/-! ### Criminal Trial Court Hierarchy -/

inductive TrialCourt where
  | magistrateThirdClass
  | magistrateSecondClass
  | magistrateFirstClass
  | sessionsCourt
  | highCourt
  deriving Repr

def TrialCourt.rank : TrialCourt → Nat
  | .magistrateThirdClass  => 1
  | .magistrateSecondClass => 2
  | .magistrateFirstClass  => 3
  | .sessionsCourt         => 4
  | .highCourt             => 5

/-- Whether `c` is not inferior to a Magistrate of the First Class (superior courts Sessions and
High Court are never excluded). -/
def courtAtLeastFirstClass (c : TrialCourt) : Bool :=
  decide (3 ≤ c.rank)

/-- Superior courts (`sessionsCourt`, `highCourt`) are always admitted by a First Class Magistrate
floor. -/
theorem courtAtLeastFirstClass_admits_superior :
    courtAtLeastFirstClass .magistrateFirstClass = true ∧
    courtAtLeastFirstClass .sessionsCourt = true ∧
    courtAtLeastFirstClass .highCourt = true ∧
    courtAtLeastFirstClass .magistrateSecondClass = false ∧
    courtAtLeastFirstClass .magistrateThirdClass = false := by
  decide +kernel

/-! ============================================================================
## 1. Land Control (Karachi Division) Act, 1952 (XI of 1952)
============================================================================ -/

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 s. 1(2) (extent). -/
def lckExtentText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "s. 1(2)"
    pdfFile  := lckPdf
    pdfPage  := 3
    verbatim := "(2) It extends to the Karachi Division." }

/-- Territorial application: Karachi Division only (substituted by A.O. 1964). -/
def lckApplies (inKarachiDivision : Bool) : Bool := inKarachiDivision

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 s. 3(1)–(3) (controlled area
declaration and `≥ 2` local-newspaper publication). -/
def lckControlledAreaText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "s. 3(1)–(3)"
    pdfFile  := lckPdf
    pdfPage  := 4
    verbatim := "The Provincial Government may, by notification in the official Gazette, declare any area to be a controlled area for the purposes of this Act. (2) In every such notification the boundaries and brief description of the area and the name of the Authorised Officer appointed for the area shall be specified. (3) The Authorised Officer shall publish every such notification or the substance thereof (a) in at least two local newspapers and (b) in such manner as he thinks fit at his office and in every ward or revenue estate of which part is included within the controlled area." }

/-- Valid controlled-area declaration & publication under s. 3(1)–(3): requires Gazette
notification specifying boundaries/description/Authorised Officer, publication in **at least 2**
local newspapers, and publication at the Authorised Officer's office and every affected ward or
revenue estate. -/
def lckControlledAreaValid (inGazette hasBoundariesAndOfficer publishedAtOfficeAndWards : Bool)
    (localNewspapers : Nat) : Bool :=
  inGazette && hasBoundariesAndOfficer && publishedAtOfficeAndWards && decide (2 ≤ localNewspapers)

/-- Publication in 2 local newspapers satisfies s. 3(3)(a); 1 newspaper does not. -/
theorem lckControlledArea_newspaper_boundary :
    lckControlledAreaValid true true true 2 = true ∧
    lckControlledAreaValid true true true 1 = false := by
  decide +kernel

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 ss. 5, 6(3) (prior written building
permission and cancellation for breach). -/
def lckPermissionText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "ss. 5, 6(3)"
    pdfFile  := lckPdf
    pdfPage  := 5
    verbatim := "no person shall erect or re-erect any building, or make or extend any excavation, in a controlled area except with the previous permission of the Authorised Officer in writing. | Any permission granted under sub-section (2) shall be liable to cancellation by the Authorised Officer for breach of any of the terms or conditions under which such permission was granted." }

/-- Erection, re-erection, or excavation in a controlled area requires uncancelled prior written
permission of the Authorised Officer (ss. 5, 6(3)). -/
def lckBuildingWorkLawful (inControlledArea hasPriorWrittenPerm permCancelled : Bool) : Bool :=
  if inControlledArea then hasPriorWrittenPerm && !permCancelled else true

/-- In a controlled area, building without prior written permission or after cancellation is unlawful. -/
theorem lckBuildingWork_requires_active_permission :
    lckBuildingWorkLawful true true false = true ∧
    lckBuildingWorkLawful true false false = false ∧
    lckBuildingWorkLawful true true true = false := by
  decide +kernel

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 ss. 7, 8, 9(1)–(2), 10 (notice-set
removal and occupier eviction periods, plus Authorised Officer extensions). -/
def lckRemovalAndEvictionText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "ss. 7, 8, 9(1)–(2), 10"
    pdfFile  := lckPdf
    pdfPage  := 5
    verbatim := "direct the owner of an unauthorised building erected prior to the date of coming into force of this Act to remove the same within the period mentioned in the notice or within such further period as may be granted by the Authorised Officer. | Simultaneously with the issue of a notice to be served on the owner of a building under section 7 or under section 8, the Authorised Officer shall issue a notice to be served upon the occupier thereof, if the occupier himself is not the owner, to vacate such building within the period mentioned therein or within such further period as may be granted by the Authorised Officer. (2) If the occupier does not vacate the building within the aforesaid period in compliance with a notice issued under sub-section (1) he shall, notwithstanding anything contained in any other law for the time being in force, be liable to be summarily evicted therefrom by the Authorised Officer | If any person fails to comply with any direction for the removal of any building given to him under section 7 or section 8 within the period fixed therefor, the Authorised Officer may cause the unauthorised building or the building under construction, as the case may be, to be removed at the owner’s expense." }

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 s. 11(1)–(2) (eviction of unauthorised
or wrongful occupants of land or building in a controlled area). -/
def lckUnauthOccupationText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "s. 11(1)–(2)"
    pdfFile  := lckPdf
    pdfPage  := 6
    verbatim := "direct any person unauthorisedly occupying or wrongfully in possession of any land or building in the controlled area to vacate such land or building within the period mentioned therein or within such further period as may be granted by the Authorised Officer. (2) If the person does not, in pursuance of a notice issued under sub-section (1), vacate the land or building within the aforesaid period, he shall, notwithstanding any provision to the contrary in any law for the time being in force, be liable to be summarily evicted therefrom by the Authorised Officer" }

/-- Compliance with an Authorised Officer notice under ss. 7, 8, 9(1), or 11(1) is timely within
`noticePeriod + grantedExtension` (the Act fixes no statutory day count). -/
def lckNoticeComplianceTimely (noticeDay complianceDay noticePeriod grantedExtension : Nat) : Bool :=
  withinWindow noticeDay complianceDay (noticePeriod + grantedExtension)

/-- Which enforcement step the Authorised Officer is taking:
* `occupierEvictionS9_2`: summary eviction of a non-owner occupier under s. 9(2). It follows an
  owner notice under s. 7 or s. 8 and requires the occupier notice that s. 9(1) says must be issued
  "simultaneously" with it.
* `removalAtOwnersExpenseS10`: removal at the owner's expense under s. 10, after non-compliance
  with a s. 7/8 direction.
* `unauthOccupantEvictionS11_2`: summary eviction under s. 11(2), after a s. 11(1) notice to an
  unauthorised or wrongful occupant. -/
inductive LckEnforcementKind where
  | occupierEvictionS9_2
  | removalAtOwnersExpenseS10
  | unauthOccupantEvictionS11_2
  deriving Repr

/-- Enforcement under ss. 9(2), 10 or 11(2) is lawful only *after*
`noticeDay + noticePeriod + grantedExtension` has passed without compliance. Only the s. 9(2)
eviction of an occupier (after a s. 7/8 owner notice) also needs the s. 9(1) simultaneous notice to
that occupier, and s. 9 reaches only an occupier who "himself is not the owner". Removal under
s. 10 and eviction under s. 11(2) are not gated on any s. 9(1) occupier notice. -/
def lckEnforcementPermitted (kind : LckEnforcementKind)
    (noticeDay actionDay noticePeriod grantedExtension : Nat)
    (occupierIsOwner simultaneousNoticeToOccupier complied : Bool) : Bool :=
  !complied &&
    (match kind with
     | .occupierEvictionS9_2 => !occupierIsOwner && simultaneousNoticeToOccupier
     | .removalAtOwnersExpenseS10 => true
     | .unauthOccupantEvictionS11_2 => true) &&
    decide (noticeDay + noticePeriod + grantedExtension < actionDay)

/-- Enforcement is barred on the last day of the notice + extension window and permitted the day
after. A s. 9(2) occupier eviction also needs the s. 9(1) simultaneous occupier notice, while s. 10
removal and s. 11(2) eviction do not. -/
theorem lckEnforcement_boundary (nd np ext : Nat) :
    lckNoticeComplianceTimely nd (nd + np + ext) np ext = true ∧
    lckNoticeComplianceTimely nd (nd + np + ext + 1) np ext = false ∧
    lckEnforcementPermitted .occupierEvictionS9_2 nd (nd + np + ext) np ext false true false
      = false ∧
    lckEnforcementPermitted .occupierEvictionS9_2 nd (nd + np + ext + 1) np ext false true false
      = true ∧
    lckEnforcementPermitted .occupierEvictionS9_2 nd (nd + np + ext + 1) np ext false false false
      = false ∧
    lckEnforcementPermitted .removalAtOwnersExpenseS10 nd (nd + np + ext + 1) np ext false false
      false = true ∧
    lckEnforcementPermitted .unauthOccupantEvictionS11_2 nd (nd + np + ext + 1) np ext false false
      false = true := by
  have hnc := withinWindow_boundary nd (np + ext)
  rw [← Nat.add_assoc nd np ext] at hnc
  have hlt : decide (nd + np + ext < nd + np + ext + 1) = true :=
    decide_eq_true (Nat.lt_succ_self (nd + np + ext))
  refine ⟨hnc.1, hnc.2, ?_, hlt, rfl, hlt, hlt⟩
  show (true && true && decide (nd + np + ext < nd + np + ext)) = false
  rw [decide_eq_false (Nat.lt_irrefl _)]
  rfl

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 s. 13 (penalty: fine up to Rs. 1,000
or, in default, simple imprisonment up to 6 months; s. 9(1) omitted from clause (b)). -/
def lckPenaltyText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "s. 13"
    pdfFile  := lckPdf
    pdfPage  := 6
    verbatim := "Whoever commits any offence by___ (a) contravening the provision of section 5, or (b) failing to comply with any direction given to him by an Authorised Officer under section 7, section 8, or under sub-section (1) of section 11, shall be punishable with a fine which may extend to one thousand rupees or, in default, with simple imprisonment which may extend to six months." }

inductive LckDirectionKind where
  | buildingWithoutPermS5
  | removeUnauthBuildingS7
  | stopAndRemoveUnderConstructionS8
  | occupierVacateS9_1
  | unauthOccupantVacateS11_1
  deriving Repr

/-- Statutory coverage of s. 13: penalizes ss. 5, 7, 8, and 11(1), **omitting s. 9(1)** (occupier's
vacate notice — a real textual omission in s. 13(b)). -/
def lckPenalizedByS13 : LckDirectionKind → Bool
  | .occupierVacateS9_1 => false
  | _ => true

/-- Exact sentencing rule under s. 13: fine-only substantive sentence (`0 < fine ≤ 1000`), with
**simple** imprisonment up to **6 months** permitted solely **in default** of paying the fine
(never rigorous, never standalone without a lawful fine, and never imposed when not in default). -/
def lckS13SentenceLawful (fine defaultMonths : Nat) (k : ImprisonmentKind)
    (inDefault : Bool) : Bool :=
  decide (0 < fine) && decide (fine ≤ 1000) &&
    if inDefault then
      decide (0 < defaultMonths) && decide (defaultMonths ≤ 6) && kindOk .simpleOnly k
    else
      decide (defaultMonths = 0)

/-- Exact boundaries of s. 13: Rs. 1,000 fine (no default prison), Rs. 1,000 fine + 6 months simple
in default are lawful; Rs. 1,001, Rs. 0, 7 months default, rigorous default, and prison without
default are all rejected; and s. 9(1) is not penalized by s. 13. -/
theorem lckS13_boundaries_and_s9_omission :
    lckS13SentenceLawful 1000 0 .simple false = true ∧
    lckS13SentenceLawful 1000 6 .simple true = true ∧
    lckS13SentenceLawful 1001 0 .simple false = false ∧
    lckS13SentenceLawful 0 6 .simple true = false ∧
    lckS13SentenceLawful 500 7 .simple true = false ∧
    lckS13SentenceLawful 500 6 .rigorous true = false ∧
    lckS13SentenceLawful 500 1 .simple false = false ∧
    lckPenalizedByS13 .occupierVacateS9_1 = false ∧
    lckPenalizedByS13 .unauthOccupantVacateS11_1 = true := by
  decide +kernel

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 ss. 14, 15 (summary trial on
prosecution application; cognizance only with prior written sanction of the "Administrator" —
left unamended by A.O. 1964). -/
def lckSummaryAndCognizanceText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "ss. 14, 15"
    pdfFile  := lckPdf
    pdfPage  := 6
    verbatim := "Any magistrate for the time being empowered to try in a summary way the offences specified in sub-section (1) of section 260 of the Code of Criminal Procedure, 1898 (V of 1898), may if he thinks fit, on application in this behalf by the prosecution, try any offence referred to in section 13 of this Act in accordance with the provision of sub-section (1) of sections 262 to 265 of that Code. 15. Cognizance of offence. ___ No court shall take cognizance of any offence punishable under this Act except with the previous sanction in writing of the Administrator." }

/-- Summary trial under s. 14 requires a CrPC s. 260(1)-empowered Magistrate and a prosecution
application; cognizance under s. 15 requires prior written sanction (textually of the
"Administrator", left unamended when A.O. 1964 omitted s. 2(i) and inserted "Commissioner"). -/
def lckSummaryTrialPermitted (magistrateEmpoweredS260 prosecutionApplied : Bool) : Bool :=
  magistrateEmpoweredS260 && prosecutionApplied

def lckCognizancePermitted (hasPriorWrittenSanction : Bool) : Bool :=
  hasPriorWrittenSanction

/-- Summary trial under s. 14 requires both CrPC s. 260(1) empowerment and a prosecution
application; cognizance under s. 15 requires prior written sanction. -/
theorem lckSummaryAndCognizance_gates :
    lckSummaryTrialPermitted true true = true ∧
    lckSummaryTrialPermitted true false = false ∧
    lckSummaryTrialPermitted false true = false ∧
    lckCognizancePermitted true = true ∧
    lckCognizancePermitted false = false := by
  decide +kernel

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 ss. 16, 17 (Civil Court bar and
15-day appeal clock to Commissioner for ss. 5, 6, 7, 8, 9, or 11; second sentence of s. 17 still
says "Administrator"). -/
def lckAppealAndBarText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "ss. 16, 17"
    pdfFile  := lckPdf
    pdfPage  := 6
    verbatim := "Every order of an Authorised Officer under section 5, 6, 7, 8, 9 or 11, shall, subject to the provision of section 17, be final, and shall not be called in question in any Civil Court. 17. Appeal. ___An appeal, if presented within fifteen days from the date of the order appealed against, shall lie to the Commissioner against every order made by an Authorised Officer, under section 5, 6, 7, 8, 9 or 11 and the decision of the Commissioner on such appeal shall be final and shall not be called in question in any Civil Court. When an appeal has been presented to the Administrator, he may make such orders pending the disposal of the appeal as he may think fit." }

inductive LckOrderSection where
  | s5 | s6 | s7 | s8 | s9 | s10 | s11 | s12
  deriving Repr

/-- Sections whose Authorised Officer orders are expressly appealable under s. 17 (and covered by
the s. 16 finality bar): ss. 5, 6, 7, 8, 9, and 11 (omitting s. 10 and s. 12). -/
def lckOrderAppealable : LckOrderSection → Bool
  | .s10 => false
  | .s12 => false
  | _ => true

/-- Bare 15-day appeal clock under s. 17 (`orderDay ≤ filedDay ≤ orderDay + 15`). -/
def lckAppealTimely (orderDay filedDay : Nat) : Bool :=
  withinWindow orderDay filedDay 15

/-- Section 17 appeal clock with the Limitation Act overlay. The appeal lies to the Commissioner,
an executive authority rather than "the Court", so Limitation Act ss. 4 and 12(2) are not applied:
the copying-time and closure inputs never extend the bare 15-day clock
(`withinSpecialLimitation_executive_is_bare`). -/
def lckAppealTimelyOverlay (orderDay filedDay copyingDays : Nat) (courtClosedOnExpiry : Bool)
    (courtReopeningDay : Option Nat) : Bool :=
  withinSpecialLimitation .executiveAuthority .appeal orderDay filedDay 15 copyingDays
    courtClosedOnExpiry courtReopeningDay

/-- The ss. 16–17 bar: a Civil Court may not question an Authorised Officer's order under
s. 5, 6, 7, 8, 9 or 11, or the Commissioner's decision on appeal
(`questionsAOOrderOrAppealDecision`). It bars only Civil Courts, so a criminal court trying a
s. 13 offence is not barred, and it never bars Art. 199 writ jurisdiction. -/
def lckCivilCourtBarred (questionsAOOrderOrAppealDecision : Bool) (forum : JudicialForum) : Bool :=
  match forum with
  | .ordinaryCivilCourt => questionsAOOrderOrAppealDecision
  | .ordinaryCriminalCourt => false
  | .highCourtArt199Writ => false

/-- Exact 15-day boundary, section scope, and Art. 199 preservation for Land Control Act ss. 16–17. -/
theorem lckAppeal_and_bar_properties (d : Nat) :
    lckAppealTimely d (d + 15) = true ∧
    lckAppealTimely d (d + 16) = false ∧
    lckOrderAppealable .s9 = true ∧
    lckOrderAppealable .s10 = false ∧
    lckCivilCourtBarred true .ordinaryCivilCourt = true ∧
    lckCivilCourtBarred false .ordinaryCivilCourt = false ∧
    lckCivilCourtBarred true .ordinaryCriminalCourt = false ∧
    lckCivilCourtBarred true .highCourtArt199Writ = false := by
  have hb := withinWindow_boundary d 15
  exact ⟨hb.1, hb.2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verbatim text: Land Control (Karachi Division) Act, 1952 ss. 22, 23 (expenses recoverable as
arrear of land revenue; s. 13 penalty does not prejudice other action). -/
def lckCostAndNonPrejudiceText : StatutoryText :=
  { act      := "Land Control (Karachi Division) Act, 1952 (XI of 1952)"
    citation := "ss. 22, 23"
    pdfFile  := lckPdf
    pdfPage  := 7
    verbatim := "Where under this Act anything is to be done at the expense of any person the expense of doing the same shall be recoverable from him as an arrear of land revenue. 23. Penalty not to prejudice other action under this Act. ___The imposition of a penalty under section 13 shall not prejudice or be prejudiced by the taking of any action under any other provision of this Act." }

/-- Under s. 23, imposing a s. 13 penalty never bars summary eviction, demolition, or s. 22
land-revenue recovery (and vice versa). -/
def lckOtherActionAllowedAfterPenalty (_penaltyImposed : Bool) : Bool := true

theorem lckPenalty_does_not_prejudice_eviction (p : Bool) :
    lckOtherActionAllowedAfterPenalty p = true := rfl

/-! ============================================================================
## 2. Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)
============================================================================ -/

/-- Verbatim text: Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962
ss. 1(2), 2(b), 2(e) (application to major ports; Authorized Officer = First Class Magistrate). -/
def palExtentAndAuthText : StatutoryText :=
  { act      := "Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)"
    citation := "ss. 1(2), 2(b), 2(e)"
    pdfFile  := palPdf
    pdfPage  := 2
    verbatim := "(2) It applies to all major ports. | “Authorized Officer” means a Magistrate of the First Class appointed by the Federal Government, by notification in the official Gazette, to exercise all or any of the powers of an Authorized Officer under this Ordinance; | “major port” means a port to which the Ports Act, 1908 (XV of 1908), for the time being extends;" }

/-- Application requires a major port under the Ports Act, 1908 (ss. 1(2), 2(e)); Authorized Officer
must be a Magistrate of the First Class appointed by Federal Government Gazette notification
(s. 2(b)). -/
def palApplies (isMajorPort : Bool) : Bool := isMajorPort

def palAuthorizedOfficerQualified (court : TrialCourt) (gazetteAppointedByFedGovt : Bool) : Bool :=
  match court with
  | .magistrateFirstClass => gazetteAppointedByFedGovt
  | _ => false

/-- Authorized Officer qualification strictly requires a First Class Magistrate appointed by
Federal Government Gazette notification (s. 2(b)). -/
theorem palAuthorizedOfficer_strict_first_class :
    palAuthorizedOfficerQualified .magistrateFirstClass true = true ∧
    palAuthorizedOfficerQualified .magistrateFirstClass false = false ∧
    palAuthorizedOfficerQualified .magistrateSecondClass true = false ∧
    palAuthorizedOfficerQualified .sessionsCourt true = false := by
  decide +kernel

/-- Verbatim text: Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962
s. 3(1)–(3) (Stage-1 Port Authority notice, complaint on default, or direct demolition if vacated
without removing structures). -/
def palStage1NoticeText : StatutoryText :=
  { act      := "Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)"
    citation := "s. 3(1)–(3)"
    pdfFile  := palPdf
    pdfPage  := 3
    verbatim := "such Port Authority may, by notice in writing, require such lessee to vacate and deliver vacant possession of such land or building, and to remove structures, if any, erected or built thereon by him, within such time as may be specified in the notice. | (3) If any person to whom a notice is issued under sub-section (1) or sub-section (2)- (a) fails to comply with the notice, the Port Authority shall make a complaint in writing to that effect to the Authorized Officer ; or (b) vacates the land or building, but does not remove the structures thereon, the Port Authority may take possession of such land or building and demolish such structures." }

inductive PalStage1Outcome where
  | compliant
  | waitNoticeExpiry
  | complainToAuthorizedOfficer
  | takePossessionAndDemolish
  deriving Repr

/-- Stage-1 statutory routing under s. 3(3) once a Port Authority written notice is issued (no fixed
number of days is mandated by the Ordinance). -/
def palStage1Action (noticeDay currentDay noticeDays : Nat)
    (vacatedLand removedStructures : Bool) : PalStage1Outcome :=
  if decide (currentDay ≤ noticeDay + noticeDays) then
    .waitNoticeExpiry
  else if vacatedLand && removedStructures then
    .compliant
  else if vacatedLand && !removedStructures then
    .takePossessionAndDemolish
  else
    .complainToAuthorizedOfficer

/-- Verbatim text: Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962
s. 4(1) (show-cause notice, hearing, and written order by Authorized Officer). -/
def palS4OrderText : StatutoryText :=
  { act      := "Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)"
    citation := "s. 4(1)"
    pdfFile  := palPdf
    pdfPage  := 3
    verbatim := "Upon receipt of complaint under section 3, the Authorized Officer shall forthwith issue notice to the person against whom the complaint has been made calling upon him to show cause why he should not be evicted from the land or building occupied by him, and after giving such person an opportunity of being heard, and if necessary, after making such further enquiry as he may think fit, the Authorized Officer, shall, by an order in writing, either- (a) permit such person to continue in occupation of the land or building, subject to such conditions as may be specified in the order ; or (b) direct such person to vacate and deliver to the Port Authority vacant possession of the land or building, and to remove structures, if any, erected or built thereon by him, within the period specified in the order." }

/-- An eviction order under s. 4(1)(b) requires complaint receipt, show-cause notice, opportunity
of being heard, and an order in writing. -/
def palS4OrderLawful (complaintReceived showCauseIssued heardOpportunity writtenOrder : Bool) :
    Bool :=
  complaintReceived && showCauseIssued && heardOpportunity && writtenOrder

/-- Stage-1 routing (s. 3(3)): if occupant vacates land after notice expiry but leaves structures,
Port Authority may directly take possession and demolish; if occupant does not vacate, Port
Authority complains to the Authorized Officer; and s. 4(1) requires show-cause + hearing. -/
theorem palStage1_and_s4_order_gates :
    palStage1Action 10 20 10 false false = .waitNoticeExpiry ∧
    palStage1Action 10 21 10 true false = .takePossessionAndDemolish ∧
    palStage1Action 10 21 10 false false = .complainToAuthorizedOfficer ∧
    palStage1Action 10 21 10 true true = .compliant ∧
    palS4OrderLawful true true true true = true ∧
    palS4OrderLawful true true false true = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Verbatim text: Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962
s. 4(2)–(3) (forcible eviction subject to s. 5 appeal order; absolute night-time eviction ban). -/
def palS4EvictionNightText : StatutoryText :=
  { act      := "Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)"
    citation := "s. 4(2)–(3)"
    pdfFile  := palPdf
    pdfPage  := 4
    verbatim := "If any person fails to comply with a direction under clause (b) of sub-section (1), the Authorized Officer may, notwithstanding anything contained in any other law for the time being in force, but subject to any order on appeal under section 5, enter upon the land or building to which the direction relates, and evict such person by such force as he may consider necessary, and demolish any or all of the said structures. (3) No person shall be evicted under sub-section (2) between sunset and sunrise." }

/-- Forcible eviction under s. 4(2)–(3) is lawful only after the order-specified period expires
without compliance, when not stayed/barred by a s. 5 appeal order, AND strictly NOT between sunset
and sunrise. -/
def palEvictionLawful (orderDay evictionDay orderPeriod : Nat)
    (complied barredByAppealOrder betweenSunsetAndSunrise : Bool) : Bool :=
  !complied && !barredByAppealOrder && !betweenSunsetAndSunrise &&
    decide (orderDay + orderPeriod < evictionDay)

/-- **Absolute night-time eviction ban (s. 4(3)):** no eviction between sunset and sunrise is ever
lawful, regardless of order expiry or non-compliance. -/
theorem palEviction_never_at_night (od ed op : Nat) (c b : Bool) :
    palEvictionLawful od ed op c b true = false := by
  unfold palEvictionLawful
  cases c <;> cases b <;> rfl

/-- Verbatim text: Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962
s. 5(1)–(2) (15-day appeal to DM/ADM; finality and mandatory bilateral hearing proviso). -/
def palAppealText : StatutoryText :=
  { act      := "Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)"
    citation := "s. 5(1)–(2)"
    pdfFile  := palPdf
    pdfPage  := 4
    verbatim := "Any person aggrieved by an order under sub-section (1) of section 4 may, within fifteen days from the date of such order, appeal, in such manner and on payment of such fee as may be prescribed, to the District Magistrate or an Additional District Magistrate | Provided that no decision on an appeal shall be taken unless both the parties thereto have been afforded an opportunity of being heard." }

/-- Bare 15-day appeal clock under s. 5(1) (`orderDay ≤ filedDay ≤ orderDay + 15`). -/
def palAppealTimely (orderDay filedDay : Nat) : Bool :=
  withinWindow orderDay filedDay 15

/-- Section 5(1) appeal clock with the Limitation Act overlay. The appeal lies to the District
Magistrate or an Additional District Magistrate, an executive authority rather than "the Court",
so Limitation Act ss. 4 and 12(2) are not applied and the bare 15-day clock governs. -/
def palAppealTimelyOverlay (orderDay filedDay copyingDays : Nat) (courtClosedOnExpiry : Bool)
    (courtReopeningDay : Option Nat) : Bool :=
  withinSpecialLimitation .executiveAuthority .appeal orderDay filedDay 15 copyingDays
    courtClosedOnExpiry courtReopeningDay

/-- Under the 1984 Proviso to s. 5(2), an appellate decision is lawful only if BOTH parties
(appellant and respondent Port Authority/occupant) were afforded an opportunity of being heard. -/
def palAppealDecisionLawful (appellantHeard respondentHeard : Bool) : Bool :=
  appellantHeard && respondentHeard

/-- Exact 15-day appeal boundary and mandatory bilateral hearing requirement under s. 5. -/
theorem palAppeal_boundary_and_hearing (d : Nat) :
    palAppealTimely d (d + 15) = true ∧
    palAppealTimely d (d + 16) = false ∧
    palAppealDecisionLawful true true = true ∧
    palAppealDecisionLawful true false = false ∧
    palAppealDecisionLawful false true = false := by
  have hb := withinWindow_boundary d 15
  exact ⟨hb.1, hb.2, rfl, rfl, rfl⟩

/-- Verbatim text: Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962
ss. 7(1)–(3), 8 (demolition-cost auction settlement and rent arrears recovery as land revenue). -/
def palCostAndRentText : StatutoryText :=
  { act      := "Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)"
    citation := "ss. 7(1)–(3), 8"
    pdfFile  := palPdf
    pdfPage  := 4
    verbatim := "If the proceeds of the sale under sub-section (2) are not sufficient to cover the cost, the balance shall be recoverable as arrears of land revenue and, if such proceeds exceed the cost, the excess shall be paid to the lessee or the unauthorized occupant. 8. Recovery of arrears of rent. If any rent payable in respect of any land or building has been in arrears on the day of recovery of possession of such land or building, the amount due on account of such arrears, with interest, if any, accrued thereon, shall be recoverable as arrears of land revenue." }

/-- Exact auction-proceeds settlement under s. 7(3): returns `(landRevenueBalance, excessToOccupant)`
where `landRevenueBalance = cost - proceeds` and `excessToOccupant = proceeds - cost`. -/
def palDemolitionSettlement (cost proceeds : Nat) : Nat × Nat :=
  (cost - proceeds, proceeds - cost)

/-- Rent arrears recovery under s. 8: total recoverable as arrears of land revenue is the unpaid
rent on the recovery-of-possession day plus accrued interest. -/
def palRentArrearsTotal (rentInArrears accruedInterest : Nat) : Nat :=
  rentInArrears + accruedInterest

/-- **Exact s. 7(3) accounting conservation:** for all demolition `cost` and auction `proceeds`,
`proceeds + landRevenueBalance = cost + excessToOccupant`, and at least one of the two is zero. -/
theorem palDemolitionSettlement_conservation (cost proceeds : Nat) :
    let (bal, exc) := palDemolitionSettlement cost proceeds
    proceeds + bal = cost + exc ∧ (bal = 0 ∨ exc = 0) := by
  dsimp [palDemolitionSettlement]
  match Nat.decLe proceeds cost with
  | isTrue hle =>
    have hexc : proceeds - cost = 0 := z_sub_zero_of_le hle
    rw [hexc, Nat.add_zero, Nat.add_comm proceeds (cost - proceeds), z_sub_add_cancel hle]
    exact ⟨rfl, Or.inr rfl⟩
  | isFalse hnot =>
    have hlt : cost < proceeds := Nat.lt_of_not_ge hnot
    have hle : cost ≤ proceeds := Nat.le_of_lt hlt
    have hbal : cost - proceeds = 0 := z_sub_zero_of_le hle
    rw [hbal, Nat.add_zero, Nat.add_comm cost (proceeds - cost), z_sub_add_cancel hle]
    exact ⟨rfl, Or.inl rfl⟩

/-- Verbatim text: Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962
s. 9 (bar of court jurisdiction). -/
def palOusterText : StatutoryText :=
  { act      := "Port Authorities Lands and Buildings (Recovery of Possession) Ordinance, 1962 (IX of 1962)"
    citation := "s. 9"
    pdfFile  := palPdf
    pdfPage  := 4
    verbatim := "Save as provided by this Ordinance no court shall question anything done under this Ordinance by or at the instance of a Port Authority, or to grant an injunction, or to make any other order, in relation to any notice or complaint issued or made by a Port Authority under this Ordinance, or in relation to any proceedings before an Authorized Officer." }

/-- The s. 9 ouster covers only its printed subject matter: questioning anything done under the
Ordinance by or at the instance of a Port Authority, or an injunction or other order about a Port
Authority notice or complaint or about proceedings before an Authorized Officer
(`concernsPortAuthorityActNoticeOrAOProceeding`). Within that scope it bars ordinary courts. It
never bars High Court Art. 199 writ jurisdiction. -/
def palCourtBarred (concernsPortAuthorityActNoticeOrAOProceeding : Bool)
    (forum : JudicialForum) : Bool :=
  ousterBarsForum concernsPortAuthorityActNoticeOrAOProceeding forum

/-! ============================================================================
## 3. Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)
============================================================================ -/

/-- Verbatim text: Jammu and Kashmir (Administration of Property) Ordinance, 1961 ss. 1(2), 2
(whole of Pakistan extent; encumbrance-free vesting on 15 August 1947). -/
def jkVestingText : StatutoryText :=
  { act      := "Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)"
    citation := "ss. 1(2), 2"
    pdfFile  := jkPdf
    pdfPage  := 2
    verbatim := "(2) It extends to the whole of Pakistan. | All immovable properties, situated in the territory of Pakistan the title to which vested in the State of Jammu and Kashmir, or the Maharaja of Jammu and Kashmir or the Maharaja of Poonch, on the fifteenth day of August, 1947, shall vest, free from all encumbrances, in the Federal Government, and shall be deemed to have so vested on that date." }

/-- Statutory vesting date under s. 2: 15 August 1947 (validated Gregorian date). -/
def jkVestingDate : Date := ⟨1947, 8, 15⟩

inductive JkTitleHolder1947 where
  | stateOfJK
  | maharajaOfJK
  | maharajaOfPoonch
  | privateOrOther
  deriving Repr

/-- Under s. 2, immovable property situated in Pakistan vests free from all encumbrances in the
Federal Government iff on 15 August 1947 title vested in the State of J&K, the Maharaja of J&K,
or the Maharaja of Poonch. -/
def jkPropertyVests (isImmovable inPakistan : Bool) (holder : JkTitleHolder1947) : Bool :=
  isImmovable && inPakistan &&
    match holder with
    | .privateOrOther => false
    | _ => true

/-- Valid vesting date and exact three qualifying title-holders under s. 2. -/
theorem jkVesting_properties :
    jkVestingDate.valid = true ∧
    jkPropertyVests true true .stateOfJK = true ∧
    jkPropertyVests true true .maharajaOfJK = true ∧
    jkPropertyVests true true .maharajaOfPoonch = true ∧
    jkPropertyVests true true .privateOrOther = false ∧
    jkPropertyVests false true .stateOfJK = false := by
  decide +kernel

/-- Verbatim text: Jammu and Kashmir (Administration of Property) Ordinance, 1961 s. 3(2)
(Administrator's disposal power requires previous written approval of Federal Government). -/
def jkDisposalApprovalText : StatutoryText :=
  { act      := "Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)"
    citation := "s. 3(2)"
    pdfFile  := jkPdf
    pdfPage  := 3
    verbatim := "subject to the previous approval in writing of the Federal Government, have the power to deal with and dispose of, all or any of the aforesaid properties" }

/-- Disposal or dealing with vested property by the Administrator requires prior written approval
of the Federal Government (s. 3(2)). -/
def jkDisposalLawful (hasPriorWrittenFedGovtApproval : Bool) : Bool :=
  hasPriorWrittenFedGovtApproval

theorem jkDisposal_requires_fed_govt_written_approval :
    jkDisposalLawful true = true ∧ jkDisposalLawful false = false := by
  decide +kernel

/-- Verbatim text: Jammu and Kashmir (Administration of Property) Ordinance, 1961 s. 3(3)
(not less than 15 days notice; summary eviction for ≥ 3 months rent default or unauthorized
occupation/wrongful possession). -/
def jkNoticeAndEvictionText : StatutoryText :=
  { act      := "Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)"
    citation := "s. 3(3)"
    pdfFile  := jkPdf
    pdfPage  := 3
    verbatim := "the Administrator after giving to the person or persons affected not less than fifteen days notice, may, in such manner as may be provided by rules, and with the use of such force as may be necessary,___ | (b) evict summarily any person who is in default in the payment of rent of any such property for not less than three months or is in unauthorized occupation or wrongful possession of any such property" }

/-- Minimum notice under s. 3(3): "not less than fifteen days notice". Reading chosen: 15 clear
days, excluding both the day the notice is given and the day of action, so action is permitted on
day `noticeDay + 16` at the earliest (`noticeDay + 16 ≤ actionDay`). -/
def jkNoticeSufficient (noticeDay actionDay : Nat) : Bool :=
  atLeastAfter noticeDay actionDay 16

/-- Summary eviction eligibility under s. 3(3)(b): requires not less than 15 clear days' notice AND
either unauthorized/wrongful occupation OR rent default of `≥ 3` months. -/
def jkSummaryEvictionPermitted (noticeDay actionDay rentDefaultMonths : Nat)
    (isUnauthorizedOrWrongful : Bool) : Bool :=
  jkNoticeSufficient noticeDay actionDay &&
    (isUnauthorizedOrWrongful || decide (3 ≤ rentDefaultMonths))

/-- Exact 15-clear-day notice boundary (day `nd + 16` permitted, `nd + 15` not) and 3-month
rent-default boundary under s. 3(3). -/
theorem jkSummaryEviction_boundaries (nd : Nat) :
    jkSummaryEvictionPermitted nd (nd + 16) 3 false = true ∧
    jkSummaryEvictionPermitted nd (nd + 15) 3 false = false ∧
    jkSummaryEvictionPermitted nd (nd + 16) 2 false = false ∧
    jkSummaryEvictionPermitted nd (nd + 16) 0 true = true := by
  have hb := atLeastAfter_boundary nd 16 (by decide +kernel)
  have h15 : nd + 16 - 1 = nd + 15 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (atLeastAfter nd (nd + 16) 16 && (false || decide (3 ≤ 3))) = true
    rw [hb.1]; rfl
  · show (atLeastAfter nd (nd + 15) 16 && (false || decide (3 ≤ 3))) = false
    rw [← h15, hb.2]; rfl
  · show (atLeastAfter nd (nd + 16) 16 && (false || decide (3 ≤ 2))) = false
    rw [hb.1]; rfl
  · show (atLeastAfter nd (nd + 16) 16 && (true || decide (3 ≤ 0))) = true
    rw [hb.1]; rfl

/-- Verbatim text: Jammu and Kashmir (Administration of Property) Ordinance, 1961 ss. 3A, 3B(1)
(adjudication of objections and 3-month appeal from date of s. 3A order). -/
def jkAppealText : StatutoryText :=
  { act      := "Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)"
    citation := "ss. 3A, 3B(1)"
    pdfFile  := jkPdf
    pdfPage  := 3
    verbatim := "If any person to whom a notice has been given under subsection (3) of section 3 files with the Administrator, within the time specified in the notice, his objection to the action proposed being taken, stating the grounds of the objection, the Administrator may, after affording such person an opportunity of being heard personally or through counsel or a duly authorised agent, pass such orders as he may deem fit. | Any person aggrieved by an order of the Administrator under section 3A may, within three months of the date of such order, prefer an appeal to such authority as the Federal Government may, by notification in the official Gazette, specify in this behalf." }

/-- Appeal under s. 3B(1) must be preferred within **3 calendar months** of the **date of the s. 3A
order** (validated Gregorian dates). -/
def jkAppealTimely (orderDate filedDate : Date) : Bool :=
  withinCalendarMonths orderDate filedDate 3

/-- Section 3B(1) appeal with the Limitation Act overlay. The appeal lies to "such authority as the
Federal Government may, by notification ... specify", so whether that authority is a Court is an
input (`forum`). Before a Court, the s. 12(2) copying time and the s. 4 reopening date apply;
before an executive authority, only the bare 3-calendar-month clock applies. -/
def jkAppealTimelyOverlay (forum : LimitationForum) (orderDate filedDate : Date)
    (copyingDays : Nat) (courtClosedOnExpiry : Bool) (courtReopeningDate : Option Date) : Bool :=
  withinCalendarMonthsOverlay forum .appeal orderDate filedDate 3 copyingDays courtClosedOnExpiry
    courtReopeningDate

/-- Calendar-month boundary check for s. 3B(1) (30 November + 3 months = 29 February in leap year
2024; 1 March 2024 is late). -/
theorem jkAppeal_calendar_boundary :
    jkAppealTimely ⟨2023, 11, 30⟩ ⟨2024, 2, 29⟩ = true ∧
    jkAppealTimely ⟨2023, 11, 30⟩ ⟨2024, 3, 1⟩ = false ∧
    jkAppealTimely ⟨2023, 11, 30⟩ ⟨2023, 11, 29⟩ = false := by
  decide +kernel

/-- Verbatim text: Jammu and Kashmir (Administration of Property) Ordinance, 1961 s. 3C (30-day
revision from communication of s. 3B order; mandatory hearing proviso). -/
def jkRevisionText : StatutoryText :=
  { act      := "Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)"
    citation := "s. 3C"
    pdfFile  := jkPdf
    pdfPage  := 4
    verbatim := "The Federal Government may, on the application of any person aggrieved by an order passed by the authority under section 3B, if the application is made within thirty days of the communication of such order to him, pass such order in relation thereto as it thinks fit: Provided that no order under this section shall be passed unless the person likely to be affected thereby has been given an opportunity of showing cause against it or of being heard personally or through counsel or a duly authorised agent." }

/-- Revision clock under s. 3C: **30 days** reckoned from **communication of the s. 3B order**
(not date of order — contrast s. 3B!). -/
def jkRevisionTimely (communicatedDay filedDay : Nat) : Bool :=
  withinWindow communicatedDay filedDay 30

/-- Section 3C revision clock with the Limitation Act overlay. The revision lies to the Federal
Government, an executive authority rather than "the Court", and Limitation Act s. 12(2) does not
cover revisions in any case. So neither copying time nor a reopening day extends the 30 days from
communication. -/
def jkRevisionTimelyOverlay (communicatedDay filedDay copyingDays : Nat)
    (courtClosedOnExpiry : Bool) (courtReopeningDay : Option Nat) : Bool :=
  withinSpecialLimitation .executiveAuthority .revision communicatedDay filedDay 30 copyingDays
    courtClosedOnExpiry courtReopeningDay

/-- Under the s. 3C Proviso, no revisional order may be passed without giving the affected person
an opportunity of showing cause or being heard personally, through counsel, or through an agent. -/
def jkRevisionOrderLawful (showCauseOrHearingGiven : Bool) : Bool :=
  showCauseOrHearingGiven

/-- Exact 30-day communication-based boundary and mandatory hearing proviso under s. 3C. -/
theorem jkRevision_boundary_and_proviso (c : Nat) :
    jkRevisionTimely c (c + 30) = true ∧
    jkRevisionTimely c (c + 31) = false ∧
    jkRevisionOrderLawful true = true ∧
    jkRevisionOrderLawful false = false := by
  have hb := withinWindow_boundary c 30
  exact ⟨hb.1, hb.2, rfl, rfl⟩

/-- Verbatim text: Jammu and Kashmir (Administration of Property) Ordinance, 1961 ss. 4(1), 5(2),
5B(2), 5C (sale proceeds account, conclusive title certificate, exemption from legal process, broad
ouster, and arrears recovery as land revenue). -/
def jkSaleAndOusterText : StatutoryText :=
  { act      := "Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)"
    citation := "ss. 4(1), 5(2), 5B(2), 5C"
    pdfFile  := jkPdf
    pdfPage  := 4
    verbatim := "The proceeds of any sale effected under section 3 shall be deposited in a special account to be called “The Sale Proceeds Account of Immovable Property of Jammu and Kashmir State”. | A certificate granted under sub-section (1) shall be conclusive proof of full title acquired by the purchaser. | Properties vested in the Federal Government under section 2 shall be exempt from all legal processes, including seizure, distress, ejectment, attachment or sale by any officer of a Court or any other authority, and no Court shall have jurisdiction, or entertain any proceedings, in respect of any such property | Any sum due, whether as rent or otherwise, in respect of any of the aforesaid properties, if not paid within the time specified by the Administrator shall be recoverable as arrears of land revenue." }

/-- Verbatim text: Jammu and Kashmir (Administration of Property) Ordinance, 1961 s. 7 (final
adjustment of the special account after J&K status determination). -/
def jkFinalAdjustmentText : StatutoryText :=
  { act      := "Jammu and Kashmir (Administration of Property) Ordinance, 1961 (III of 1961)"
    citation := "s. 7"
    pdfFile  := jkPdf
    pdfPage  := 5
    verbatim := "The account mentioned in sub-section (1) of section 4 shall be adjusted after the status of Jammu and Kashmir has been finally determined." }

/-- Vested J&K property is exempt from ordinary legal processes. The s. 5B(2) ouster reaches only
proceedings "in respect of any such property" (`inRespectOfVestedProperty`), and never bars
Art. 199 writ jurisdiction. Final account adjustment awaits final determination of the status of
Jammu and Kashmir (s. 7). -/
def jkCourtBarred (inRespectOfVestedProperty : Bool) (forum : JudicialForum) : Bool :=
  ousterBarsForum inRespectOfVestedProperty forum

def jkAccountAdjustable (jkStatusFinallyDetermined : Bool) : Bool :=
  jkStatusFinallyDetermined

/-- Under ss. 5B(2) and 7, ordinary courts are ousted while High Court Art. 199 writ jurisdiction
survives, and the Sale Proceeds Account cannot be finally adjusted until J&K's status is
finally determined. -/
theorem jkOuster_and_account_adjustment :
    jkCourtBarred true .ordinaryCivilCourt = true ∧
    jkCourtBarred false .ordinaryCivilCourt = false ∧
    jkCourtBarred true .highCourtArt199Writ = false ∧
    jkAccountAdjustable false = false ∧
    jkAccountAdjustable true = true := by
  decide +kernel

/-! ============================================================================
## 4. West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 (W.P. Act XXV of 1958)
============================================================================ -/

/-- Verbatim text: West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 ss. 1(2),
3(1) (Miani Sahib Graveyard, Lahore extent; Committee composition with Chairman and Govt-specified
members; no fixed statutory member count, term, or quorum). -/
def wpgExtentAndCommitteeText : StatutoryText :=
  { act      := "West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 (W.P. Act XXV of 1958)"
    citation := "ss. 1(2), 3(1)"
    pdfFile  := wpgPdf
    pdfPage  := 3
    verbatim := "It extends to the graveyard known as the Miani Sahib Graveyard, Lahore, and the Government may, by notification, extend all or any of the provisions of this Act, to any other graveyard in West Pakistan. | the Government shall appoint for one or more of such graveyards a Committee which shall consist of a Chairman, and such number of other official and non-official members as may from time to time be specified by the Government." }

/-- Territorial application: directly covers Miani Sahib Graveyard, Lahore, or any West Pakistan
graveyard to which Government extends provisions by notification (s. 1(2)). -/
def wpgApplies (isMianiSahibLahore notifiedExtensionInWP : Bool) : Bool :=
  isMianiSahibLahore || notifiedExtensionInWP

/-- Committee composition under s. 3(1): requires a Chairman plus Government-specified official
and non-official members (the Act itself fixes NO numeric member count, term of office, or quorum;
those are delegated to rules under s. 19(2)(a)–(b)). -/
def wpgCommitteeValid (hasChairman matchesGovtSpecification : Bool) : Bool :=
  hasChairman && matchesGovtSpecification

/-- Verbatim text: West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 ss. 6, 7,
8(1)–(2) (3-month exclusion application; District & Sessions Judge Tribunal qualification; 1-year
post-exclusion compulsory acquisition clock). -/
def wpgExclusionTribunalAcqText : StatutoryText :=
  { act      := "West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 (W.P. Act XXV of 1958)"
    citation := "ss. 6, 7, 8(1)–(2)"
    pdfFile  := wpgPdf
    pdfPage  := 4
    verbatim := "Any person who claims to have acquired any title to any land or property included within the limits defined in the notification issued under section 5, may within three months of the date of such notification, apply to the Government for the exclusion of such land or property from the area of the graveyard. 7. Appointment of a Tribunal. The Government shall appoint a Tribunal consisting of a person who is, has been or is qualified to be appointed a District and Sessions Judge | The Government may, within one year from the date of an order under sub-section (1), declare by notification in the Official Gazette, that the land or property or any part thereof excluded from the area of the graveyard under sub-section (1) is required for the purpose of graveyard and after making such declaration, acquire the land or the property, as far as may be, in accordance with the provisions of the Land Acquisition Act, 1894 (I of 1894)." }

/-- Application for exclusion under s. 6: within **3 calendar months** of the s. 5 preliminary
notification date. -/
def wpgExclusionAppTimely (prelimNotifDate appDate : Date) : Bool :=
  withinCalendarMonths prelimNotifDate appDate 3

inductive WpgJudgeStatus where
  | servingDistrictAndSessionsJudge
  | formerDistrictAndSessionsJudge
  | qualifiedForDistrictAndSessionsJudge
  | unqualified
  deriving Repr

/-- Tribunal qualification under s. 7: is, has been, or is qualified to be appointed a District
and Sessions Judge. -/
def wpgTribunalQualified : WpgJudgeStatus → Bool
  | .unqualified => false
  | _ => true

/-- Post-exclusion acquisition declaration under s. 8(2): within **1 calendar year (12 months)**
from the date of the Tribunal's s. 8(1) exclusion order. -/
def wpgAcquisitionDeclarationTimely (exclusionOrderDate declarationDate : Date) : Bool :=
  withinCalendarMonths exclusionOrderDate declarationDate 12

/-- Verbatim text: West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 ss. 9
(including proviso), 10, 11, 13 (9-month building-material removal cap, District Magistrate
forcible removal, 1-month High Court appeal, and trust vesting). -/
def wpgRemovalAppealTrustText : StatutoryText :=
  { act      := "West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 (W.P. Act XXV of 1958)"
    citation := "ss. 9, 10, 11, 13"
    pdfFile  := wpgPdf
    pdfPage  := 5
    verbatim := "Provided that if the property includes a building the Tribunal shall fix a period, not exceeding nine months within which such person shall remove the building materials. 10. Steps taken on non-compliance of order under section 9. If an order made under section 9 is not complied with, within the period specified in the order, the Tribunal may require the District Magistrate of the district to take such steps, including the forcible removal from such land or property of all the occupiers thereof | 11. Appeal. Any person aggrieved by a final order passed by the Tribunal in proceedings under sub-section (1) of section 8 or section 9 or 10 may appeal to the High Court within one month of the date of the order and any order passed by the High Court in appeal shall be final. | 13. Graveyard to be a trust. The possession of the entire land and property comprising the graveyard as defined in the notification issued under section 12 shall vest in the Committee and shall be held by it in trust for use as a graveyard" }

/-- Under the s. 9 proviso, where the property includes a building, the Tribunal fixes a period "not
exceeding nine months" for removing the building materials. The period is given by its last day
(`removalDeadline`), counted from the Tribunal's order. It is lawful iff both dates are valid and
`orderDate < removalDeadline ≤ orderDate + 9 calendar months`, so periods of days (e.g. 15 days)
are representable. -/
def wpgBuildingRemovalPeriodLawful (orderDate removalDeadline : Date) : Bool :=
  orderDate.valid && removalDeadline.valid && orderDate.lt removalDeadline &&
    removalDeadline.le (orderDate.addMonths 9)

/-- Appeal to the High Court under s. 11: within **1 calendar month** of the date of a final
Tribunal order under s. 8(1), s. 9, or s. 10. -/
def wpgAppealTimely (orderDate filedDate : Date) : Bool :=
  withinCalendarMonths orderDate filedDate 1

/-- Section 11 appeal to the High Court with the Limitation Act overlay. This is a Court
proceeding, so Limitation Act s. 12(2) excludes the copying time and s. 4 saves a filing on the
exact day the High Court re-opens if it was closed on the expiry date (both via s. 29(2)). The
expiry date is `orderDate + 1 calendar month + copyingDays`. -/
def wpgAppealTimelyOverlay (orderDate filedDate : Date) (copyingDays : Nat)
    (courtClosedOnExpiry : Bool) (courtReopeningDate : Option Date) : Bool :=
  withinCalendarMonthsOverlay .court .appeal orderDate filedDate 1 copyingDays courtClosedOnExpiry
    courtReopeningDate

/-- Exact clocks and caps across W.P. Graveyards Act ss. 6, 8(2), 9 proviso, and 11. A 15-day
removal period is lawful. For the s. 11 appeal against an order of 31 January 2025, the
corresponding date is 28 February. With 10 copying days the appeal is timely until 10 March
(5 March is timely, 11 March is late). If the High Court is closed on 10 March and re-opens on
12 March, only 12 March itself is saved. -/
theorem wpg_clocks_and_caps :
    wpgExclusionAppTimely ⟨2025, 1, 15⟩ ⟨2025, 4, 15⟩ = true ∧
    wpgExclusionAppTimely ⟨2025, 1, 15⟩ ⟨2025, 4, 16⟩ = false ∧
    wpgAcquisitionDeclarationTimely ⟨2024, 2, 29⟩ ⟨2025, 2, 28⟩ = true ∧
    wpgAcquisitionDeclarationTimely ⟨2024, 2, 29⟩ ⟨2025, 3, 1⟩ = false ∧
    wpgBuildingRemovalPeriodLawful ⟨2025, 1, 1⟩ ⟨2025, 1, 16⟩ = true ∧
    wpgBuildingRemovalPeriodLawful ⟨2025, 1, 1⟩ ⟨2025, 10, 1⟩ = true ∧
    wpgBuildingRemovalPeriodLawful ⟨2025, 1, 1⟩ ⟨2025, 10, 2⟩ = false ∧
    wpgBuildingRemovalPeriodLawful ⟨2025, 1, 1⟩ ⟨2025, 1, 1⟩ = false ∧
    wpgAppealTimely ⟨2025, 1, 31⟩ ⟨2025, 2, 28⟩ = true ∧
    wpgAppealTimely ⟨2025, 1, 31⟩ ⟨2025, 3, 1⟩ = false ∧
    wpgAppealTimelyOverlay ⟨2025, 1, 31⟩ ⟨2025, 3, 5⟩ 10 false none = true ∧
    wpgAppealTimelyOverlay ⟨2025, 1, 31⟩ ⟨2025, 3, 10⟩ 10 false none = true ∧
    wpgAppealTimelyOverlay ⟨2025, 1, 31⟩ ⟨2025, 3, 11⟩ 10 false none = false ∧
    wpgAppealTimelyOverlay ⟨2025, 1, 31⟩ ⟨2025, 3, 12⟩ 10 true (some ⟨2025, 3, 12⟩) = true ∧
    wpgAppealTimelyOverlay ⟨2025, 1, 31⟩ ⟨2025, 3, 13⟩ 10 true (some ⟨2025, 3, 12⟩) = false ∧
    wpgAppealTimelyOverlay ⟨2025, 1, 31⟩ ⟨2028, 1, 1⟩ 10 true (some ⟨2025, 3, 12⟩) = false := by
  decide +kernel

/-- Verbatim text: West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 ss. 19(2)(a)–(b),
20, 21 (rule-delegated Committee term/procedure; 3-month / Rs. 1,000 / both penalty; authorised
complaint cognizance gate). -/
def wpgPenaltyAndCognizanceText : StatutoryText :=
  { act      := "West Pakistan Graveyards (Preservation and Maintenance) Act, 1958 (W.P. Act XXV of 1958)"
    citation := "ss. 19(2)(a)–(b), 20, 21"
    pdfFile  := wpgPdf
    pdfPage  := 7
    verbatim := "(a) the regulation of the procedure and conduct of business by the Committee and the Tribunal; (b) the constitution of the Committee, its powers and functions, the term of office of members | 20. Penalties. | shall, on conviction by a Magistrate, be punished with imprisonment of either description for a term which may extend to three months, or with fine which may extend to one thousand rupees, or with both. 21. Cognizance of offences under the Act. No court shall take cognizance of an offence under this Act, except on the complaint of a person authorised by the Government in this behalf." }

/-- Penalty band under s. 20: imprisonment of either description up to 3 months, or fine up to
Rs. 1,000, or both. -/
def wpgPenaltyBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 3
    maxFine     := some 1000
    description := .eitherDescription
    mode        := .eitherOrBoth }

/-- Cognizance gate under s. 21: requires complaint of a person authorised by the Government. -/
def wpgCognizancePermitted (complaintByGovtAuthorisedPerson : Bool) : Bool :=
  complaintByGovtAuthorisedPerson

/-- Territorial extent (Miani Sahib direct coverage), Committee Chairman requirement, Tribunal
District & Sessions Judge qualifications (s. 7), and s. 21 cognizance gate. -/
theorem wpgExtent_tribunal_and_cognizance :
    wpgApplies true false = true ∧
    wpgApplies false false = false ∧
    wpgCommitteeValid true true = true ∧
    wpgCommitteeValid false true = false ∧
    wpgTribunalQualified .servingDistrictAndSessionsJudge = true ∧
    wpgTribunalQualified .formerDistrictAndSessionsJudge = true ∧
    wpgTribunalQualified .qualifiedForDistrictAndSessionsJudge = true ∧
    wpgTribunalQualified .unqualified = false ∧
    wpgCognizancePermitted true = true ∧
    wpgCognizancePermitted false = false := by
  decide +kernel

/-- Exact s. 20 penalty boundaries (either description ≤ 3 months, fine ≤ Rs. 1,000, or both). -/
theorem wpgPenalty_boundaries :
    sentenceLawful wpgPenaltyBand 3 .rigorous 1000 true = true ∧
    sentenceLawful wpgPenaltyBand 3 .simple 0 true = true ∧
    sentenceLawful wpgPenaltyBand 0 .simple 1000 true = true ∧
    sentenceLawful wpgPenaltyBand 4 .simple 0 true = false ∧
    sentenceLawful wpgPenaltyBand 0 .simple 1001 true = false ∧
    sentenceLawful wpgPenaltyBand 0 .simple 0 true = false := by
  decide +kernel

/-! ============================================================================
## 5. West Pakistan Horse-race Betting Tax Act, 1958 (W.P. Act IV of 1958)
============================================================================ -/

/-- Verbatim text: West Pakistan Horse-race Betting Tax Act, 1958 s. 1(2) (extent). -/
def hbtExtentText : StatutoryText :=
  { act      := "West Pakistan Horse-race Betting Tax Act, 1958 (W.P. Act IV of 1958)"
    citation := "s. 1(2)"
    pdfFile  := hbtPdf
    pdfPage  := 2
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas." }

/-- Territorial application: whole of the Province of West Pakistan, except the Tribal Areas
(substituted by W.P. Ord. VI of 1964, s. 2). -/
def hbtApplies (inWestPakistan inTribalAreas : Bool) : Bool :=
  inWestPakistan && !inTribalAreas

/-- Verbatim text: West Pakistan Horse-race Betting Tax Act, 1958 ss. 3(1), 4(1) (20% ceilings on
totalizator tax and book-maker betting tax; no minimum-stake exemption). -/
def hbtRatesText : StatutoryText :=
  { act      := "West Pakistan Horse-race Betting Tax Act, 1958 (W.P. Act IV of 1958)"
    citation := "ss. 3(1), 4(1)"
    pdfFile  := hbtPdf
    pdfPage  := 3
    verbatim := "Government may, by notification, from time to time, direct that a tax not exceeding 20 per cent (hereinafter referred to as the “totalizator tax”) shall be levied on backers in respect of all moneys paid by them into any totalizator by way of bets. | Government may, by notification from time to time, direct that a tax not exceeding twenty per centum (hereinafter referred to as the “betting tax”) shall be levied and paid out of all moneys paid or agreed to be paid to the book-makers by backers in respect of bets made in a place within the race enclosure which the manager has set apart for the purposes of such betting." }

/-- Lawful notified tax rate (whole percentage points) for totalizator tax (s. 3(1)) or
book-maker betting tax (s. 4(1)): `ratePct ≤ 20`. There is NO statutory minimum-stake exemption. -/
def hbtRateLawful (ratePct : Nat) : Bool :=
  decide (ratePct ≤ 20)

/-- Whole-rupee floor of tax on `stakeRupees` at notified rate `ratePct`%. -/
def hbtTaxRupees (stakeRupees ratePct : Nat) : Nat :=
  stakeRupees * ratePct / 100

/-- For any stake and any lawful notified rate (`≤ 20%`), the computed tax never exceeds 20% of
the stake (proved axiom-free using `Statutes.z_div_le_div_right`). -/
theorem hbtTax_bounded_by_20pct (stake ratePct : Nat) (h : hbtRateLawful ratePct = true) :
    hbtTaxRupees stake ratePct ≤ hbtTaxRupees stake 20 := by
  have hr : ratePct ≤ 20 := of_decide_eq_true h
  exact z_div_le_div_right 100 (z_mul_le_mul_left stake hr)

/-- Exact 20% rate boundary: 20% is lawful, 21% is ultra vires. -/
theorem hbtRate_boundary :
    hbtRateLawful 20 = true ∧ hbtRateLawful 21 = false := by
  decide +kernel

/-- Verbatim text: West Pakistan Horse-race Betting Tax Act, 1958 ss. 6 proviso, 7 (book-maker
liability shift order; per-meeting tax not exceeding Rs. 500 in lieu of ss. 3 and 4). -/
def hbtLiabilityAndInLieuText : StatutoryText :=
  { act      := "West Pakistan Horse-race Betting Tax Act, 1958 (W.P. Act IV of 1958)"
    citation := "ss. 6 proviso, 7"
    pdfFile  := hbtPdf
    pdfPage  := 4
    verbatim := "Provided that where the manager satisfies the Director, Excise and Taxation that a particular amount of betting tax has remained undeposited for reasons beyond his control and that the book-maker concerned is responsible for not making it over to him, the Director, Excise and Taxation, may pass an order to the effect that the liability to deposit that amount is that of the book-maker. 7. Tax in lieu of taxes under sections 3 and 4. The manager of every race-meeting in any local area in respect of which a notification has not been issued under section 3 or section 4 shall pay to the Government by way of tax, in respect of such meeting, such amount not exceeding five hundred rupees as may be prescribed." }

/-- Per-meeting tax in lieu of ss. 3 & 4 (s. 7): applies where neither s. 3 nor s. 4 is notified
in the local area, in "such amount not exceeding five hundred rupees as may be prescribed" per
race-meeting. -/
def hbtInLieuTaxLawful (hasS3OrS4Notification : Bool) (meetingTaxRupees : Nat) : Bool :=
  !hasS3OrS4Notification && decide (meetingTaxRupees ≤ 500)

/-- Liability shift from manager to book-maker under the s. 6 proviso. The two inputs are the
conditions the manager must satisfy the Director of. Even when both hold, the proviso says only
that the Director "may pass an order": this returns whether the Director is *empowered* to shift
liability, not whether the shift is compelled. -/
def hbtShiftLiabilityToBookmaker (beyondManagerControl bookmakerFailedToMakeOver : Bool) : Bool :=
  beyondManagerControl && bookmakerFailedToMakeOver

/-- Verbatim text: West Pakistan Horse-race Betting Tax Act, 1958 ss. 9, 10(1)(a)–(b), 10(2)–(3)
(reasoned exemptions; evasion penalty up to `max(5 × tax, Rs. 1,000)` + mandatory hearing proviso;
Rs. 500 contravention fine; 30-day appeal excluding copying time — noting W.P. Ord. X of 1964
self-appeal anomaly). -/
def hbtPenaltyAndAppealText : StatutoryText :=
  { act      := "West Pakistan Horse-race Betting Tax Act, 1958 (W.P. Act IV of 1958)"
    citation := "ss. 9, 10(1)(a)–(b), 10(2)–(3)"
    pdfFile  := hbtPdf
    pdfPage  := 5
    verbatim := "The Government may, by notification showing reasons for such exemption exempt any race-meeting | If payment of any tax due under this Act is evaded or the tax is not deposited within the prescribed time, the Director, Excise and Taxation, may determine the person or persons liable in this respect and may impose a penalty not exceeding five times the amount of tax or rupees one thousand whichever is greater, in addition to the tax evaded or unpaid: Provided that no order shall be made under this clause making any person or persons liable for the payment of a tax or imposing on any such person or persons a penalty without giving such person or persons an opportunity of being heard and showing cause against the proposed order. (b) Any person who contravenes the provisions of this Act or the rules made thereunder or fails to comply with any direction given under this Act or the rules made thereunder, shall be punished with fine which may extend to five hundred rupees. | Any person aggrieved by an order passed by the Director, Excise and Taxation, under clause (a) of sub-section (1) may appeal to the Director Excise and Taxation, within thirty days of the order, exclusive of the time required to get a copy thereof" }

/-- Statutory maximum administrative penalty under s. 10(1)(a): `max (5 * tax) 1000` (in addition
to the tax evaded or unpaid). -/
def hbtEvasionPenaltyCap (evadedTax : Nat) : Nat :=
  max (5 * evadedTax) 1000

/-- Lawfulness of a s. 10(1)(a) penalty order: requires prior hearing/show-cause opportunity (1965
Proviso) and `penalty ≤ max (5 * evadedTax) 1000`. -/
def hbtEvasionPenaltyLawful (evadedTax penalty : Nat) (heardAndShowCauseGiven : Bool) : Bool :=
  heardAndShowCauseGiven && decide (penalty ≤ hbtEvasionPenaltyCap evadedTax)

/-- Exact crossover theorem for s. 10(1)(a): for `evadedTax ≤ 200` the Rs. 1,000 floor governs;
for `200 ≤ evadedTax` the `5 * evadedTax` multiple governs. -/
theorem hbtEvasionPenaltyCap_crossover (tax : Nat) :
    (tax ≤ 200 → hbtEvasionPenaltyCap tax = 1000) ∧
    (200 ≤ tax → hbtEvasionPenaltyCap tax = 5 * tax) := by
  constructor
  · intro hle
    have h5 : 5 * tax ≤ 1000 := z_mul_le_mul_left 5 hle
    unfold hbtEvasionPenaltyCap
    rw [Nat.max_def, if_pos h5]
  · intro hge
    have h5 : 1000 ≤ 5 * tax := z_mul_le_mul_left 5 hge
    unfold hbtEvasionPenaltyCap
    rw [Nat.max_def]
    match Nat.decLe (5 * tax) 1000 with
    | isTrue hle =>
      rw [if_pos hle]
      exact Nat.le_antisymm h5 hle
    | isFalse hnot =>
      rw [if_neg hnot]

/-- Contravention offence band under s. 10(1)(b): fine-only up to Rs. 500. -/
def hbtContraventionBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 0
    maxFine     := some 500
    description := .unstated
    mode        := .fineOnly }

/-- Section 10(2) appeal clock: **30 days** of the order, expressly **exclusive of copying time**
(the Act's own printed exclusion). Note the W.P. Ord. X of 1964 drafting anomaly whereby s. 10(2)
literally names Director, Excise & Taxation as both original and appellate authority. -/
def hbtAppealTimely (orderDay filedDay copyingDays : Nat) : Bool :=
  withinWindowExcluding orderDay filedDay 30 copyingDays

/-- Section 10(2) with the Limitation Act overlay. The appeal lies to the Director, Excise and
Taxation, an executive authority rather than "the Court", so Limitation Act ss. 4 and 12(2) are
not applied. Only the Act's own printed copying-time exclusion counts: it is folded into the
period as `30 + copyingDays`, and closure inputs never extend it (`hbtAppealOverlay_eq_statutory`). -/
def hbtAppealTimelyOverlay (orderDay filedDay copyingDays : Nat) (courtClosedOnExpiry : Bool)
    (courtReopeningDay : Option Nat) : Bool :=
  withinSpecialLimitation .executiveAuthority .appeal orderDay filedDay (30 + copyingDays) 0
    courtClosedOnExpiry courtReopeningDay

/-- The s. 10(2) overlay coincides exactly with the Act's own 30-days-plus-copying-time clock. -/
theorem hbtAppealOverlay_eq_statutory (d f c : Nat) (closed : Bool) (reopen : Option Nat) :
    hbtAppealTimelyOverlay d f c closed reopen = hbtAppealTimely d f c := by
  show withinSpecialLimitation .executiveAuthority .appeal d f (30 + c) 0 closed reopen =
    withinWindowExcluding d f 30 c
  rw [withinSpecialLimitation_executive_is_bare]
  show (decide (d ≤ f) && decide (f ≤ d + (30 + c))) =
    (decide (d ≤ f) && decide (f ≤ d + 30 + c))
  rw [Nat.add_assoc d 30 c]

/-- Exact s. 10(1)(b) fine-only boundary and s. 10(2) 30-day + copying-time appeal boundary. -/
theorem hbtPenalty_and_appeal_boundaries (d c : Nat) :
    hbtAppealTimely d (d + 30 + c) c = true ∧
    hbtAppealTimely d (d + 30 + c + 1) c = false ∧
    sentenceLawful hbtContraventionBand 0 .simple 500 true = true ∧
    sentenceLawful hbtContraventionBand 0 .simple 501 true = false ∧
    sentenceLawful hbtContraventionBand 1 .simple 500 true = false := by
  have hb := withinWindowExcluding_boundary d 30 c
  exact ⟨hb.1, hb.2, rfl, rfl, rfl⟩

/-- Verbatim text: West Pakistan Horse-race Betting Tax Act, 1958 s. 10(4) proviso (mandatory
hearing before Government revision). -/
def hbtRevisionProvisoText : StatutoryText :=
  { act      := "West Pakistan Horse-race Betting Tax Act, 1958 (W.P. Act IV of 1958)"
    citation := "s. 10(4) proviso"
    pdfFile  := hbtPdf
    pdfPage  := 6
    verbatim := "Provided that the Government shall not under this sub-section pass an order revising or modifying any order affecting any person without giving such person an opportunity of being heard." }

/-- Government revision under s. 10(4) cannot adversely revise/modify an order without hearing the
affected person. -/
def hbtRevisionOrderLawful (affectsPerson hearingGiven : Bool) : Bool :=
  !affectsPerson || hearingGiven

/-- Section 7 in-lieu tax not exceeding Rs. 500 (only without s. 3/4 notification), s. 6 proviso
liability-shift power, s. 10(1)(a) mandatory show-cause hearing, and s. 10(4) revision hearing
proviso. -/
theorem hbtInLieu_shift_and_hearing_provisos :
    hbtInLieuTaxLawful false 500 = true ∧
    hbtInLieuTaxLawful false 501 = false ∧
    hbtInLieuTaxLawful true 500 = false ∧
    hbtShiftLiabilityToBookmaker true true = true ∧
    hbtShiftLiabilityToBookmaker false true = false ∧
    hbtEvasionPenaltyLawful 100 1000 true = true ∧
    hbtEvasionPenaltyLawful 100 1000 false = false ∧
    hbtEvasionPenaltyLawful 100 1001 true = false ∧
    hbtRevisionOrderLawful true true = true ∧
    hbtRevisionOrderLawful true false = false := by
  decide +kernel

/-! ============================================================================
## 6. West Pakistan Tobacco Vend Act, 1958 (W.P. Act XXXVIII of 1958)
============================================================================ -/

/-- Verbatim text: West Pakistan Tobacco Vend Act, 1958 s. 1(2)–(3) (extent and retrospective
1 April 1958 commencement). -/
def tvExtentAndCommencementText : StatutoryText :=
  { act      := "West Pakistan Tobacco Vend Act, 1958 (W.P. Act XXXVIII of 1958)"
    citation := "s. 1(2)–(3)"
    pdfFile  := tvPdf
    pdfPage  := 2
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas. (3) It shall be deemed to have come into force from the first of April, 1958." }

/-- Territorial application (s. 1(2)) and retrospective commencement date (s. 1(3)): 1 April 1958
(assented 30 April 1958). -/
def tvApplies (inWestPakistan inTribalAreas : Bool) : Bool :=
  inWestPakistan && !inTribalAreas

def tvCommencementDate : Date := ⟨1958, 4, 1⟩

def tvAssentDate : Date := ⟨1958, 4, 30⟩

/-- Section 1(3) back-dates commencement strictly before the 30 April 1958 assent date. -/
theorem tv_retrospective_commencement :
    tvCommencementDate.valid = true ∧
    tvAssentDate.valid = true ∧
    tvCommencementDate.lt tvAssentDate = true := by
  decide +kernel

/-- Verbatim text: West Pakistan Tobacco Vend Act, 1958 ss. 2(h), 3 (urban area definition;
retail-only licensing requirement with grower exemption; no wholesale licensing). -/
def tvLicenceScopeText : StatutoryText :=
  { act      := "West Pakistan Tobacco Vend Act, 1958 (W.P. Act XXXVIII of 1958)"
    citation := "ss. 2(h), 3"
    pdfFile  := tvPdf
    pdfPage  := 3
    verbatim := "“urban area” means any area within the limits of a municipality, town committee, cantonment or railway station. 3. Prohibition against dealing in manufactured tobacco without dealer’s licence. No person who does not grow tobacco himself or with the aid of the members of his family or by tenants or hired labour shall keep for retail sale or sell by retail manufactured tobacco in any urban area without a dealer’s licence." }

inductive TvAreaKind where
  | municipality
  | townCommittee
  | cantonment
  | railwayStation
  | ruralNonUrban
  deriving Repr

/-- Whether an area is an "urban area" under s. 2(h). -/
def tvIsUrbanArea : TvAreaKind → Bool
  | .ruralNonUrban => false
  | _ => true

/-- Whether a dealer's licence is required under s. 3: ONLY for **retail** sale (or keeping for
retail sale) of manufactured tobacco in an **urban area** by a person who is **NOT** a tobacco
grower (self, family, tenants, or hired labour). Wholesale sales and rural sales are outside s. 3. -/
def tvLicenceRequired (area : TvAreaKind) (isRetail isManufacturedTobacco isTobaccoGrower : Bool) :
    Bool :=
  tvIsUrbanArea area && isRetail && isManufacturedTobacco && !isTobaccoGrower

/-- Grower exemption, wholesale exclusion, and rural exclusion under ss. 2(h), 3. -/
theorem tvLicenceRequired_exemptions :
    tvLicenceRequired .municipality true true false = true ∧
    tvLicenceRequired .railwayStation true true false = true ∧
    tvLicenceRequired .municipality true true true = false ∧
    tvLicenceRequired .municipality false true false = false ∧
    tvLicenceRequired .ruralNonUrban true true false = false := by
  decide +kernel

/-- Verbatim text: West Pakistan Tobacco Vend Act, 1958 ss. 5(1)–(2), 6, 7, 8 (Rs. 100 fine,
licence suspension/cancellation, additional licence-fee direction, Rs. 100 composition cap, and
SHO investigation powers excluding warrantless arrest). -/
def tvPenaltyCompInvestText : StatutoryText :=
  { act      := "West Pakistan Tobacco Vend Act, 1958 (W.P. Act XXXVIII of 1958)"
    citation := "ss. 5(1)–(2), 6, 7, 8"
    pdfFile  := tvPdf
    pdfPage  := 3
    verbatim := "shall be punishable with fine which may extend to one hundred rupees. (2) When any person is convicted under sub-section (1) of a breach of any of the conditions of his licence, the Collector may suspend or cancel his licence. 6. Powers of Magistrate to direct payment of licence fees in addition to fine. When any person who does not hold a dealer’s licence is convicted of an offence under sub-section (1) of section 5, the Magistrate may direct that such person shall pay, in addition to the fine imposed on him, the fees payable for a dealer’s licence. 7. Composition of offences. The Collector or any Magistrate authorised by him may accept from any person against whom a reasonable suspicion exists that he has committed an offence under this Act, a sum of money not exceeding one hundred rupees by way of composition for such offence or alleged offence. | exercise the same powers in respect of the investigation (except the power to arrest without warrant) as an officer in charge of a police station may exercise in a cognizable case." }

/-- Dealer offence band under s. 5(1): fine-only up to **Rs. 100**. -/
def tvDealerOffenceBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 0
    maxFine     := some 100
    description := .unstated
    mode        := .fineOnly }

/-- Lawfulness of a composition sum under s. 7: positive sum not exceeding **Rs. 100**. -/
def tvCompositionLawful (sumRupees : Nat) : Bool :=
  decide (0 < sumRupees) && decide (sumRupees ≤ 100)

/-- Under s. 8, Excise & Taxation officers have SHO investigation powers **except** warrantless
arrest (`false`). Under s. 6, upon conviction of an unlicensed person under s. 5(1), the
Magistrate may direct payment of dealer's licence fees in addition to the fine. -/
def tvExciseCanArrestWithoutWarrant : Bool := false

def tvAdditionalLicenceFeeDirectionPermitted (convictedUnderS5_1 holdsDealersLicence : Bool) :
    Bool :=
  convictedUnderS5_1 && !holdsDealersLicence

/-- Verbatim text: West Pakistan Tobacco Vend Act, 1958 ss. 9, 10 (3-month / Rs. 500 / both
penalty for officer's vexatious search/arrest; cognizance by any Magistrate within 6 months on
Collector's or authorised officer's complaint). -/
def tvVexatiousAndCognizanceText : StatutoryText :=
  { act      := "West Pakistan Tobacco Vend Act, 1958 (W.P. Act XXXVIII of 1958)"
    citation := "ss. 9, 10"
    pdfFile  := tvPdf
    pdfPage  := 4
    verbatim := "with imprisonment for a term which may extend to three months or with fine which may extend to five hundred rupees or with both. 10. Cognizance of offences. No magistrate shall take cognizance of any offence punishable under this Act except on the complaint of the Collector or an officer authorised by him in this behalf, within six months of the date on which the offence is alleged to have been committed." }

/-- Officer vexatious search/detention/arrest penalty band under s. 9: imprisonment (description
unstated) up to 3 months, or fine up to Rs. 500, or both. -/
def tvVexatiousBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 3
    maxFine     := some 500
    description := .unstated
    mode        := .eitherOrBoth }

/-- Cognizance gate and 6-month limitation under s. 10: **no minimum Magistrate-class floor**
("No magistrate"), requires Collector/authorised-officer complaint AND cognizance within **6
calendar months** of the alleged offence date. Reading chosen: "within six months" is applied to
the date the Magistrate takes cognizance. The text can also be read as fixing the date of the
complaint; under that reading a complaint made in time would suffice even if cognizance were taken
later. The cognizance-date reading is the stricter of the two. -/
def tvCognizancePermitted (_court : TrialCourt) (complaintByCollectorOrAuth : Bool)
    (offenceDate cognizanceDate : Date) : Bool :=
  complaintByCollectorOrAuth && withinCalendarMonths offenceDate cognizanceDate 6

/-- Exact boundaries for Tobacco Vend Act ss. 5, 7, 8, 9, 10 — including that officer vexatious
search (Rs. 500 + 3 months) strictly exceeds the dealer fine ceiling (Rs. 100 fine-only). -/
theorem tv_penalties_composition_and_cognizance :
    sentenceLawful tvDealerOffenceBand 0 .simple 100 true = true ∧
    sentenceLawful tvDealerOffenceBand 0 .simple 101 true = false ∧
    sentenceLawful tvDealerOffenceBand 1 .simple 100 true = false ∧
    tvCompositionLawful 100 = true ∧
    tvCompositionLawful 101 = false ∧
    tvExciseCanArrestWithoutWarrant = false ∧
    sentenceLawful tvVexatiousBand 3 .rigorous 500 true = true ∧
    sentenceLawful tvVexatiousBand 4 .simple 0 true = false ∧
    sentenceLawful tvVexatiousBand 0 .simple 501 true = false ∧
    tvCognizancePermitted .magistrateThirdClass true ⟨2025, 1, 10⟩ ⟨2025, 7, 10⟩ = true ∧
    tvCognizancePermitted .magistrateFirstClass true ⟨2025, 1, 10⟩ ⟨2025, 7, 11⟩ = false ∧
    tvCognizancePermitted .magistrateFirstClass false ⟨2025, 1, 10⟩ ⟨2025, 2, 10⟩ = false := by
  decide +kernel

/-- Verbatim text: West Pakistan Tobacco Vend Act, 1958 s. 11 (power to enter and inspect
licensed premises during permitted sale hours or open hours and examine accounts). -/
def tvInspectionText : StatutoryText :=
  { act      := "West Pakistan Tobacco Vend Act, 1958 (W.P. Act XXXVIII of 1958)"
    citation := "s. 11"
    pdfFile  := tvPdf
    pdfPage  := 4
    verbatim := "Any officer of the Excise and Taxation Department not below such rank as Government may prescribe may__ (a) enter and inspect at any time within the hours during which sale is permitted or at any other time during which the same may be open, any place in which manufactured tobacco is kept for sale by any person holding a licence under this Act; and (b) examine accounts maintained in such place." }

/-- Inspection under s. 11 requires prescribed Excise & Taxation rank, licensed premises, and entry
either during permitted sale hours or while the premises are open. -/
def tvInspectionPermitted (officerHasPrescribedRank premisesLicensed
    withinPermittedSaleHours premisesOpen : Bool) : Bool :=
  officerHasPrescribedRank && premisesLicensed && (withinPermittedSaleHours || premisesOpen)

/-- Section 6 additional licence-fee direction applies only to unlicensed convicts, and s. 11
forbids entering closed licensed premises outside permitted sale hours. -/
theorem tvInspection_and_fee_direction :
    tvAdditionalLicenceFeeDirectionPermitted true false = true ∧
    tvAdditionalLicenceFeeDirectionPermitted true true = false ∧
    tvInspectionPermitted true true true false = true ∧
    tvInspectionPermitted true true false true = true ∧
    tvInspectionPermitted true true false false = false := by
  decide +kernel

/-! ============================================================================
## 7. West Pakistan Tolls on Roads and Bridges Ordinance, 1962 (W.P. Ord. VIII of 1962)
============================================================================ -/

/-- Verbatim text: West Pakistan Tolls on Roads and Bridges Ordinance, 1962 ss. 1(2), 3 (extent;
levy by Gazette notification; within the Ordinance, exemptions solely by Government declaration). -/
def trbExtentAndLevyText : StatutoryText :=
  { act      := "West Pakistan Tolls on Roads and Bridges Ordinance, 1962 (W.P. Ord. VIII of 1962)"
    citation := "ss. 1(2), 3"
    pdfFile  := trbPdf
    pdfPage  := 3
    verbatim := "(2) It extends to the whole of the Province of the West Pakistan, except the Tribal Areas. | Government may cause tolls to be levied on all persons, animals, vehicles or other things using, crossing or passing over any road or bridge vesting in it or which may hereafter vest in it at such rates as it may notify in the Official Gazette: Provided that Government may declare any person or any class or classes of persons, animals, vehicles or other things to be exempt from the payment of such tolls." }

/-- Verbatim text: Tolls (Army and Air Force) Act, 1901 (II of 1901) s. 1(2) (whole-of-Pakistan
extent). -/
def tolls1901ExtentText : StatutoryText :=
  { act      := "Tolls (Army and Air Force) Act, 1901 (II of 1901)"
    citation := "s. 1(2)"
    pdfFile  := tolls1901Pdf
    pdfPage  := 2
    verbatim := "(2) it extends to the whole of Pakistan." }

/-- Verbatim text: Tolls (Army and Air Force) Act, 1901 ss. 2(i), 3(a) ("public authority" includes
a Provincial Government; exemption of all officers, soldiers and airmen of the Pakistan Army, the
Pakistan Air Force and any Irregular Corps). -/
def tolls1901S3aText : StatutoryText :=
  { act      := "Tolls (Army and Air Force) Act, 1901 (II of 1901)"
    citation := "ss. 2(i), 3(a)"
    pdfFile  := tolls1901Pdf
    pdfPage  := 3
    verbatim := "(i) “public authority” means the Federal Government or a Provincial Government, or a local authority, | 3. Exemptions from tolls. The following persons and property, namely:- (a) all officers, soldiers and airmen of- (i) the Pakistan Army and the | Pakistan Air Force, (ii) any Irregular Corps, or" }

/-- Verbatim text: Tolls (Army and Air Force) Act, 1901 s. 3 (operative words: exemption from
road and bridge tolls demandable under any Act or Ordinance of any legislature or public authority
in Pakistan). -/
def tolls1901S3OperativeText : StatutoryText :=
  { act      := "Tolls (Army and Air Force) Act, 1901 (II of 1901)"
    citation := "s. 3 (operative words)"
    pdfFile  := tolls1901Pdf
    pdfPage  := 5
    verbatim := "shall be exempted from payment of any tolls- | (ii) in passing along or over any turnpike or other road or bridge, or (iii) on being carried by means of any ferry, otherwise demandable by virtue of any Act, Ordinance, Regulation, order or direction of any legislature or other public authority in Pakistan:" }

/-- Territorial extent (s. 1(2)). -/
def trbApplies (inWestPakistan inTribalAreas : Bool) : Bool :=
  inWestPakistan && !inTribalAreas

/-- Toll liability (s. 3). A toll is payable only where a rate is notified in the Gazette, and not
where:
* the Government has declared an exemption under the s. 3 proviso (`exemptedByGovtDeclaration`).
  Within the 1962 Ordinance itself this is the only exemption: the Ordinance prints no police or
  military exemption, and s. 16 merely obliges police to assist toll-collectors; or
* the user is exempt under the federal Tolls (Army and Air Force) Act, 1901
  (`exemptUnderTollsArmyAirForce1901`). That Act extends to the whole of Pakistan (s. 1(2)) and
  exempts the persons and property in s. 3(a)–(k) (e.g. all officers, soldiers and airmen of the
  Pakistan Army, the Pakistan Air Force and any Irregular Corps) from tolls "in passing along or
  over any turnpike or other road or bridge" otherwise demandable under "any Act, Ordinance ... of
  any legislature or other public authority in Pakistan", a Provincial Government being a "public
  authority" (s. 2(i)). It therefore applies directly to tolls levied under this Ordinance, with no
  Government declaration needed. -/
def trbTollPayable (rateNotified exemptedByGovtDeclaration exemptUnderTollsArmyAirForce1901 : Bool) :
    Bool :=
  rateNotified && !exemptedByGovtDeclaration && !exemptUnderTollsArmyAirForce1901

/-- A notified toll is payable unless a Government declaration or the 1901 Act exempts the user. An
Army or Air Force officer crossing a notified West Pakistan toll bridge owes no toll even without
any Government declaration. -/
theorem trbTollPayable_exemptions :
    trbTollPayable true false false = true ∧
    trbTollPayable true true false = false ∧
    trbTollPayable true false true = false ∧
    trbTollPayable false false false = false := by
  decide +kernel

/-- Verbatim text: West Pakistan Tolls on Roads and Bridges Ordinance, 1962 ss. 7(1), 8(1)–(3), 9,
10 (5-year lease cap; 3-month Govt cancellation notice; 30-day compensation appeal to Commissioner;
1-month lessee surrender notice; 1-year / lease-term compounding caps). -/
def trbLeaseAndCompoundText : StatutoryText :=
  { act      := "West Pakistan Tolls on Roads and Bridges Ordinance, 1962 (W.P. Ord. VIII of 1962)"
    citation := "ss. 7(1), 8(1)–(3), 9, 10"
    pdfFile  := trbPdf
    pdfPage  := 4
    verbatim := "Government may, from time to time, lease out the tolls of a bridge or road, by public auction or private contract for any period not exceeding five years | Government may cancel the lease of the tolls on any bridge or road on the expiration of the three months’ notice in writing to the lessee of its intention to do so. | Any party dissatisfied with the award of the Collector given under sub-section (2) may, within thirty days of the date of such award, appeal to the Commissioner, whose decision shall be final. 9. Lease may surrender lease.__ The lessee of the tolls of any bridge or road may surrender his lease on the expiration of one month’s notice in writing to Government of his intention to do so, on payment of such compensation as Government may direct. 10. Tolls may be compounded.__ Any person entrusted with the management of the collection of tolls under this Ordinance may, for a period not exceeding one year, or where the tolls on any bridge or road have been let under section 7, the lessee of such tolls may, for the period of the lease or any shorter period, compound for the tolls payable for passage over such bridge or road." }

/-- Lease term ceiling under s. 7(1): "any period not exceeding five years", measured in months so
that sub-year leases (e.g. 6 months) are representable: `0 < leaseMonths ≤ 60`. -/
def trbLeaseTermLawful (leaseMonths : Nat) : Bool :=
  decide (0 < leaseMonths) && decide (leaseMonths ≤ 60)

/-- Government lease cancellation under s. 8(1): "on the expiration of the three months' notice".
Permitted only on a date strictly after the corresponding date 3 calendar months after the notice
(`afterExpirationOfCalendarMonths`). -/
def trbGovtCancellationPermitted (noticeDate cancelDate : Date) : Bool :=
  afterExpirationOfCalendarMonths noticeDate cancelDate 3

/-- Appeal to Commissioner against Collector's compensation award under s. 8(3): within **30 days**
of the award date. -/
def trbCompAppealTimely (awardDay filedDay : Nat) : Bool :=
  withinWindow awardDay filedDay 30

/-- Section 8(3) with the Limitation Act overlay. The appeal lies to the Commissioner, an executive
authority rather than "the Court", so Limitation Act ss. 4 and 12(2) are not applied and the bare
30-day clock governs. -/
def trbCompAppealTimelyOverlay (awardDay filedDay copyingDays : Nat) (courtClosedOnExpiry : Bool)
    (courtReopeningDay : Option Nat) : Bool :=
  withinSpecialLimitation .executiveAuthority .appeal awardDay filedDay 30 copyingDays
    courtClosedOnExpiry courtReopeningDay

/-- Lessee surrender under s. 9: "on the expiration of one month's notice", so only on a date
strictly after the corresponding date 1 calendar month after the notice, AND on payment of
Government-directed compensation. -/
def trbLesseeSurrenderPermitted (noticeDate surrenderDate : Date) (compPaid : Bool) : Bool :=
  compPaid && afterExpirationOfCalendarMonths noticeDate surrenderDate 1

/-- Toll compounding period ceiling under s. 10 (in months): a manager may compound "for a period
not exceeding one year" (`≤ 12` months); a s. 7 lessee "for the period of the lease or any shorter
period" (`≤ leaseMonths`). -/
def trbCompoundingLawful (isLessee : Bool) (leaseMonths compoundMonths : Nat) : Bool :=
  decide (0 < compoundMonths) &&
    if isLessee then
      trbLeaseTermLawful leaseMonths && decide (compoundMonths ≤ leaseMonths)
    else
      decide (compoundMonths ≤ 12)

/-- Because a s. 7 lease cannot exceed 5 years (60 months), no lawful lessee compounding can exceed
60 months. -/
theorem trbCompounding_lessee_bounded_by_60_months (lm cm : Nat)
    (h : trbCompoundingLawful true lm cm = true) : cm ≤ 60 := by
  have hright := z_and_right h
  have hlease := z_and_left hright
  have hcm_le_lm : cm ≤ lm := of_decide_eq_true (z_and_right hright)
  have hlm_le_60 : lm ≤ 60 := of_decide_eq_true (z_and_right hlease)
  exact Nat.le_trans hcm_le_lm hlm_le_60

/-- Exact lease, cancellation, surrender, appeal, and compounding boundaries under ss. 7–10: a
6-month lease is lawful; 3 months' notice given 10 January expires at the close of 10 April, so
cancellation is permitted from 11 April; 1 month's notice given 31 January expires at the close
of 28 February, so surrender is permitted from 1 March. -/
theorem trb_lease_and_notice_boundaries (d : Nat) :
    trbLeaseTermLawful 6 = true ∧
    trbLeaseTermLawful 60 = true ∧
    trbLeaseTermLawful 61 = false ∧
    trbLeaseTermLawful 0 = false ∧
    trbGovtCancellationPermitted ⟨2025, 1, 10⟩ ⟨2025, 4, 11⟩ = true ∧
    trbGovtCancellationPermitted ⟨2025, 1, 10⟩ ⟨2025, 4, 10⟩ = false ∧
    trbLesseeSurrenderPermitted ⟨2025, 1, 31⟩ ⟨2025, 3, 1⟩ true = true ∧
    trbLesseeSurrenderPermitted ⟨2025, 1, 31⟩ ⟨2025, 2, 28⟩ true = false ∧
    trbLesseeSurrenderPermitted ⟨2025, 1, 31⟩ ⟨2025, 3, 1⟩ false = false ∧
    trbCompAppealTimely d (d + 30) = true ∧
    trbCompAppealTimely d (d + 31) = false ∧
    trbCompoundingLawful false 0 12 = true ∧
    trbCompoundingLawful false 0 13 = false ∧
    trbCompoundingLawful true 6 6 = true ∧
    trbCompoundingLawful true 6 7 = false := by
  have hb := withinWindow_boundary d 30
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel, hb.1, hb.2, by decide +kernel, by decide +kernel, by decide +kernel,
         by decide +kernel⟩

/-- Verbatim text: West Pakistan Tolls on Roads and Bridges Ordinance, 1962 ss. 13, 14, 15, 16
(Rs. 200 refusal/evasion fine; 6-month / Rs. 500 / both unlawful-levy penalty; 24-hour seizure
wait, next non-Sunday/non-holiday afternoon auction, double-toll release proviso; police duty to
assist). -/
def trbPenaltiesAndSeizureText : StatutoryText :=
  { act      := "West Pakistan Tolls on Roads and Bridges Ordinance, 1962 (W.P. Ord. VIII of 1962)"
    citation := "ss. 13, 14, 15, 16"
    pdfFile  := trbPdf
    pdfPage  := 5
    verbatim := "shall be punished with fine which may extend to two hundred rupees. | shall be liable, on conviction before a Magistrate, to imprisonment for a term not exceeding six months, or to a fine not exceeding five hundred rupees, or both. | if any toll, together with the cost arising from such seizure, remains undischarged for twenty-four hours, the case shall be brought before the officer appointed to superintendent the collection of the tolls, who shall thereupon issue a notice that on the afternoon of the next day, exclusive of Sunday and any closed holiday, he shall sell such property by auction | Provided that if at any time before the sale has actually begun the person whose property has been seized tenders the amount of all expenses incurred, and double the toll payable by him, the property seized shall forth-with be released. 16. Police officers to assist toll-collectors.__ Every police officer shall be bound to assist a toll-collector, when required, in the discharge of his duties under this Ordinance" }

/-- Refusal, fraudulent/forcible evasion, or obstruction penalty band under s. 13: fine-only up to
**Rs. 200**. -/
def trbRefusalBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 0
    maxFine     := some 200
    description := .unstated
    mode        := .fineOnly }

/-- Unlawful levy, extortion, or unlawful seizure/sale penalty band under s. 14: imprisonment
(description unstated) up to **6 months**, or fine up to **Rs. 500**, or both. -/
def trbUnlawfulLevyBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 6
    maxFine     := some 500
    description := .unstated
    mode        := .eitherOrBoth }

/-- Auction notice under s. 15 requires **24 hours** of undischarged toll + seizure cost; the
scheduled auction must be on the afternoon of the next day that is neither Sunday nor a closed
holiday. -/
def trbAuctionNoticePermitted (seizureHour noticeHour : Nat) (discharged : Bool) : Bool :=
  !discharged && atLeastAfter seizureHour noticeHour 24

def trbAuctionSlotLawful (isNextOpenDayAfternoon isSunday isClosedHoliday : Bool) : Bool :=
  isNextOpenDayAfternoon && !isSunday && !isClosedHoliday

/-- Mandatory release proviso under s. 15: before sale has actually begun, tendering all expenses
incurred plus **double the toll payable** compels immediate release. -/
def trbReleaseRequired (saleHasBegun : Bool) (expenses toll tendered : Nat) : Bool :=
  !saleHasBegun && decide (expenses + 2 * toll ≤ tendered)

/-- Exact s. 15 boundaries: 24-hour seizure wait, Sunday/holiday exclusion, and double-toll
release threshold (`expenses + 2 * toll` releases; one rupee less when `toll > 0` does not; once
sale has begun release is no longer mandatory). -/
theorem trbSeizure_and_penalties_boundaries (h exp toll : Nat) (ht : 0 < toll) :
    trbAuctionNoticePermitted h (h + 24) false = true ∧
    trbAuctionNoticePermitted h (h + 23) false = false ∧
    trbAuctionSlotLawful true true false = false ∧
    trbAuctionSlotLawful true false true = false ∧
    trbReleaseRequired false exp toll (exp + 2 * toll) = true ∧
    trbReleaseRequired false exp toll (exp + 2 * toll - 1) = false ∧
    trbReleaseRequired true exp toll (exp + 2 * toll) = false ∧
    sentenceLawful trbRefusalBand 0 .simple 200 true = true ∧
    sentenceLawful trbRefusalBand 0 .simple 201 true = false ∧
    sentenceLawful trbUnlawfulLevyBand 6 .rigorous 500 true = true ∧
    sentenceLawful trbUnlawfulLevyBand 7 .simple 0 true = false := by
  have hb := atLeastAfter_boundary h 24 (by decide +kernel)
  have h23 : h + 24 - 1 = h + 23 := rfl
  have h2t : 0 < 2 * toll := by
    have : 1 * toll ≤ 2 * toll := z_mul_le_mul_right (by decide +kernel) toll
    rw [Nat.one_mul] at this
    exact z_pos_of_le_pos ht this
  have hpos : 0 < exp + 2 * toll := z_pos_of_le_pos h2t (Nat.le_add_left (2 * toll) exp)
  have hlt : exp + 2 * toll - 1 < exp + 2 * toll := z_sub_lt_self hpos
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · show (true && atLeastAfter h (h + 24) 24) = true
    rw [hb.1]; rfl
  · show (true && atLeastAfter h (h + 23) 24) = false
    rw [← h23, hb.2]; rfl
  · exact decide_eq_true (Nat.le_refl _)
  · exact decide_eq_false (Nat.not_le_of_gt hlt)

/-- Verbatim text: West Pakistan Tolls on Roads and Bridges Ordinance, 1962 s. 17 (bar of court
jurisdiction on compensation or rent/lease-money abatement). -/
def trbOusterText : StatutoryText :=
  { act      := "West Pakistan Tolls on Roads and Bridges Ordinance, 1962 (W.P. Ord. VIII of 1962)"
    citation := "s. 17"
    pdfFile  := trbPdf
    pdfPage  := 6
    verbatim := "No proceeding shall lie in any Court in respect of the amount of compensation payable under section 8 or 9 or the abatement of any rent or lease-money payable under this Ordinance." }

/-- The s. 17 ouster reaches only proceedings "in respect of the amount of compensation payable
under section 8 or 9 or the abatement of any rent or lease-money"
(`concernsSec8Or9CompensationOrRentAbatement`). It does NOT bar a criminal court trying an offence
under s. 13 or 14, or any other proceeding outside that subject matter, and never bars High Court
Art. 199 writ jurisdiction. -/
def trbCourtBarred (concernsSec8Or9CompensationOrRentAbatement : Bool) (forum : JudicialForum) :
    Bool :=
  ousterBarsForum concernsSec8Or9CompensationOrRentAbatement forum

/-- A criminal trial under Tolls Ordinance ss. 13–14 is outside s. 17, so it is not barred; a civil
suit over s. 8 compensation is barred; Art. 199 is never barred. -/
theorem trbCourtBarred_subject_matter :
    trbCourtBarred false .ordinaryCriminalCourt = false ∧
    trbCourtBarred true .ordinaryCivilCourt = true ∧
    trbCourtBarred true .highCourtArt199Writ = false := by
  decide +kernel

/-! ============================================================================
## 8. West Pakistan Foodstuffs (Control) Act, 1958 (W.P. Act XX of 1958)
============================================================================ -/

/-- Verbatim text: West Pakistan Foodstuffs (Control) Act, 1958 ss. 1(2), 2(a), 3(1) (extent,
enumerated foodstuffs, and notified-order control power; note header omits Act number XX and
s. 2(b) prints "Government o West Pakistan"). -/
def wpfExtentAndDefText : StatutoryText :=
  { act      := "West Pakistan Foodstuffs (Control) Act, 1958 (W.P. Act XX of 1958)"
    citation := "ss. 1(2), 2(a), 3(1)"
    pdfFile  := wpfPdf
    pdfPage  := 2
    verbatim := "(2) It extends to the whole of West Pakistan, except the Tribal Areas. | “foodstuff” means any of the following classes of commodities:__ (i) wheat, wheat atta, maida, rawa and suji; (ii) rice and paddy; (iii) sugar; and (iv) such other commodity or class of commodities as may be declared and notified by the Government to be foodstuffs for the purposes of this Act; | The Government, so far as it appears to it to be necessary or expedient for maintaining supplies of any foodstuffs or for securing its equitable distribution and availability at fair prices, may, by notified order, provide for regulating or prohibiting the keeping, storage, movement, transport, supply distribution, disposal, acquisition, use or consumption thereof and trade and commerce therein." }

inductive WpfCommodity where
  | wheatOrProducts   -- wheat, wheat atta, maida, rawa, suji
  | riceOrPaddy
  | sugar
  | otherCommodity (declaredByNotif : Bool)
  deriving Repr

/-- Territorial extent (s. 1(2)) and statutory foodstuff classification (s. 2(a)). -/
def wpfApplies (inWestPakistan inTribalAreas : Bool) : Bool :=
  inWestPakistan && !inTribalAreas

def wpfIsFoodstuff : WpfCommodity → Bool
  | .wheatOrProducts => true
  | .riceOrPaddy => true
  | .sugar => true
  | .otherCommodity b => b

/-- Verbatim text: West Pakistan Foodstuffs (Control) Act, 1958 s. 6(1) (3-year imprisonment or
uncapped fine or both, plus forfeiture unless Court records reasons in writing). -/
def wpfS6PenaltyText : StatutoryText :=
  { act      := "West Pakistan Foodstuffs (Control) Act, 1958 (W.P. Act XX of 1958)"
    citation := "s. 6(1)"
    pdfFile  := wpfPdf
    pdfPage  := 3
    verbatim := "If any person contravenes any order made under section 3, he shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both and, if the order so provides, any Court trying such contravention shall direct that any property in respect of which the Court is satisfied that the order has been contravened shall be forfeited to the Government, unless for reasons to be recorded in writing, it is of the opinion that the direction should not be made in respect of the whole, or as the case may be, a part of the property." }

/-- Penalty band under s. 6(1) (and identically ss. 6(3) and 9): imprisonment (description
unstated) up to **3 years**, or **uncapped fine** (subject to General Clauses Act s. 25 + PPC s. 63
non-excessiveness), or both. -/
def wpfPenaltyBand : SentenceBand :=
  { unit        := .years
    maxTerm     := 3
    maxFine     := none
    description := .unstated
    mode        := .eitherOrBoth }

/-- Under s. 6(1), property forfeiture is mandatory when the notified order provides for forfeiture
and the contravention is proved, UNLESS the Court records reasons in writing to exempt it. -/
def wpfPropertyForfeitureRequired (orderProvidesForfeiture contraventionProved
    writtenReasonsNotToForfeit : Bool) : Bool :=
  orderProvidesForfeiture && contraventionProved && !writtenReasonsNotToForfeit

/-- Verbatim text: West Pakistan Foodstuffs (Control) Act, 1958 ss. 6(2)–(3), 8, 9, 10, 11(1), 12
(carrier liability & mandatory conveyance forfeiture without opt-out; dangling s. 6(3) reference to
non-existent s. 3(3); corporate-officer reverse burden; false statements; PPC s. 21 public-servant
cognizance gate; court ouster; reverse permit burden). -/
def wpfCarrierCorpCognizanceText : StatutoryText :=
  { act      := "West Pakistan Foodstuffs (Control) Act, 1958 (W.P. Act XX of 1958)"
    citation := "ss. 6(2)–(3), 8, 9, 10, 11(1), 12"
    pdfFile  := wpfPdf
    pdfPage  := 4
    verbatim := "The owner of any vessel, conveyance or animal carrying any property in respect of which an order under section 3 is contravened, shall, if the carrying is part of the transaction involving the contravention and if he knew or had reason to believe that the contravention was being committed, be deemed to have contravened the order, and, in addition to the punishment to which he is liable under sub-section (1), the vessel, conveyance, or animal shall when the order provides for forfeiture of the property in respect of which the order is contravened, be forfeited to the Government. (3) If any person to whom a direction is given under sub-section (3) of section 3 fails to comply with the direction, he shall be punished with imprisonment for a term which may extend to three years, or with fine, or with both. | every director, manager, secretary or other officer or agent thereof shall, unless he proves that the contravention took place without his knowledge or that he exercised all due diligence to prevent such contravention, be deemed to be guilty of such contravention. | he shall be punished with imprisonment for a term which may extend to three years or with fine or with both. 10. Cognizance of offences. No Court shall take cognizance of any offence punishable under this Act except on a report in writing of the facts constituting such offence made by a person who is a public servant as defined in section 21 of the Pakistan Penal Code, 1860 (XLV of 1860). 11. Presumption as to orders. (1) No order made in exercise of any power conferred by or under this Act shall be called in question in any Court. | the burden of proving that he has such authority, permit, licence or other document, shall be on him." }

/-- Carrier owner vicarious liability & mandatory conveyance forfeiture under s. 6(2) (notably
lacking the written-reasons opt-out present in s. 6(1)!). -/
def wpfCarrierForfeitureRequired (partOfTransaction knewOrReasonToBelieve
    orderProvidesForfeiture : Bool) : Bool :=
  partOfTransaction && knewOrReasonToBelieve && orderProvidesForfeiture

/-- Corporate-officer reverse burden under s. 8: deemed guilty unless the officer proves lack of
knowledge OR all due diligence. -/
def wpfCorporateOfficerGuilty (companyContravened provedNoKnowledge provedDueDiligence : Bool) :
    Bool :=
  companyContravened && !provedNoKnowledge && !provedDueDiligence

/-- Cognizance gate under s. 10: written report of facts by a PPC s. 21 public servant (the Act
contains NO summary-trial provision). -/
def wpfCognizancePermitted (writtenFactReportByPpcS21PublicServant : Bool) : Bool :=
  writtenFactReportByPpcS21PublicServant

/-- The s. 11(1) ouster stops any Court from questioning "any order made in exercise of any power
conferred by or under this Act" (`questionsOrderMadeUnderAct`). It does not stop a criminal court
from trying an offence under the Act, and it never bars High Court Art. 199 writ jurisdiction. -/
def wpfCourtBarred (questionsOrderMadeUnderAct : Bool) (forum : JudicialForum) : Bool :=
  ousterBarsForum questionsOrderMadeUnderAct forum

/-- Exact s. 6(1)/9 sentencing boundaries (including PPC s. 63 non-excessiveness guard), forfeiture
asymmetry between s. 6(1) and s. 6(2), and s. 8 reverse burden. -/
theorem wpf_penalty_forfeiture_and_corporate_rules :
    sentenceLawful wpfPenaltyBand 3 .rigorous 50000 true = true ∧
    sentenceLawful wpfPenaltyBand 3 .rigorous 50000 false = false ∧
    sentenceLawful wpfPenaltyBand 4 .simple 0 true = false ∧
    wpfPropertyForfeitureRequired true true true = false ∧
    wpfPropertyForfeitureRequired true true false = true ∧
    wpfCarrierForfeitureRequired true true true = true ∧
    wpfCorporateOfficerGuilty true false false = true ∧
    wpfCorporateOfficerGuilty true true false = false ∧
    wpfCorporateOfficerGuilty true false true = false := by
  decide +kernel

/-- Universal GCA s. 25 + PPC s. 63 guard on W.P. Foodstuffs (Control) Act s. 6(1)/9: NO positive
fine is lawful if marked excessive (`fineNotExcessive = false`), for ANY fine amount `f > 0`.
Also verifies statutory foodstuff coverage (s. 2(a)) and s. 10 cognizance gate. -/
theorem wpfPenalty_uncapped_and_cognizance (t : Nat) (k : ImprisonmentKind) {f : Nat}
    (hf : 0 < f) :
    sentenceLawful wpfPenaltyBand t k f false = false ∧
    wpfIsFoodstuff .wheatOrProducts = true ∧
    wpfIsFoodstuff .riceOrPaddy = true ∧
    wpfIsFoodstuff .sugar = true ∧
    wpfIsFoodstuff (.otherCommodity false) = false ∧
    wpfCognizancePermitted true = true ∧
    wpfCognizancePermitted false = false :=
  ⟨sentenceLawful_uncapped_requires_nonexcessive wpfPenaltyBand rfl t k hf,
   rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ============================================================================
## 9. Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 (XXVII of 1953)
============================================================================ -/

/-- Verbatim text: Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 ss. 1(2),
2(b) (Karachi Division extent; mutual-exclusion carve-out of Essential Supplies Act, 1946 essential
commodities). -/
def keaExtentAndDefText : StatutoryText :=
  { act      := "Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 (XXVII of 1953)"
    citation := "ss. 1(2), 2(b)"
    pdfFile  := keaPdf
    pdfPage  := 2
    verbatim := "(2) It extends to the Karachi Division. | “essential article” means any article, other than an “essential commodity” within the meaning of section 2 of the Essential Supplies (Temporary Powers) Act, 1946 (XXIV of 1946), which the Commissioner may, from time" }

/-- Territorial extent (s. 1(2): Karachi Division) and s. 2(b) carve-out: an article is an
"essential article" only if it is NOT an "essential commodity" under s. 2 of the Essential
Supplies (Temporary Powers) Act, 1946 AND has been declared by the Commissioner by notification. -/
def keaApplies (inKarachiDivision : Bool) : Bool := inKarachiDivision

def keaIsEssentialArticle (declaredByCommissioner is1946EssentialCommodity : Bool) : Bool :=
  declaredByCommissioner && !is1946EssentialCommodity

/-- Verbatim text: Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 ss. 3(1),
4(1) (maximum-price fixation and prohibition overriding any contract). -/
def keaMaxPriceText : StatutoryText :=
  { act      := "Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 (XXVII of 1953)"
    citation := "ss. 3(1), 4(1)"
    pdfFile  := keaPdf
    pdfPage  := 3
    verbatim := "The Commissioner may, by notification, fix the maximum prices above which no essential article shall be sold by any wholesaler, retailer, trader or any other person, and the prices so fixed may be different in different localities. | Notwithstanding anything contained in any contract, no wholesaler, retailer, trader or other person shall sell or purchase, or deliver or accept delivery of, any essential article at a price exceeding the maximum price fixed under sub‑section (1) of section 3." }

/-- Price compliance under ss. 3(1), 4(1): transaction price must not exceed the locality maximum
price, notwithstanding any prior contract. -/
def keaTransactionPriceLawful (txPrice maxLocalityPrice : Nat) : Bool :=
  decide (txPrice ≤ maxLocalityPrice)

/-- Verbatim text: Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 ss. 4(2),
5(1)–(2), 6, 7, 8 (marking, possession ceiling & immediate excess reporting, dealer licensing,
directed sales at ≤ max price, and s. 8 prohibition against withholding of sales — NOT a penalty
clause). -/
def keaControlsAndWithholdingText : StatutoryText :=
  { act      := "Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 (XXVII of 1953)"
    citation := "ss. 4(2), 5(1)–(2), 6, 7, 8"
    pdfFile  := keaPdf
    pdfPage  := 4
    verbatim := "No trader shall sell or offer or exhibit for sale any essential articles in respect of which marking of sale prices has been required under sub‑section (2) of section 3 unless such article has been so marked. | no wholesaler, retailer, trader or other person shall keep in his possession or under his control any essential article in excess of the quantity specified in such notification. | no trader or class of traders shall deal in any essential article except under, and in accordance with the conditions of, a licence issued in this behalf by the Commissioner | direct any wholesaler, retailer, or trader holding stocks of any essential article to sell the whole or a specified part thereof at prices not exceeding the maximum fixed under subsection (1) of section 3 | 8. Prohibition against withholding of sales. No wholesaler, retailer or trader shall, unless previously authorised in writing to do so by the Commissioner, withhold from sale or refuse to" }

/-- Possession ceiling under s. 5(1)–(2): holding quantity `≤ cap` is lawful; holding `> cap` on
the notification date is lawful only if reported forthwith and handled per Commissioner's
direction. -/
def keaPossessionLawful (qty cap : Nat) (heldOnNotifDate reportedAndObeyed : Bool) : Bool :=
  decide (qty ≤ cap) || (heldOnNotifDate && reportedAndObeyed)

/-- Section 8 (withholding of sales): withholding or refusing to sell within quantity limits is
lawful ONLY with prior written authorisation of the Commissioner. -/
def keaWithholdingLawful (priorWrittenCommissionerAuth : Bool) : Bool :=
  priorWrittenCommissionerAuth

/-- Verbatim text: Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 s. 9(2)
(exclusive storage in registered godown). -/
def keaGodownText : StatutoryText :=
  { act      := "Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 (XXVII of 1953)"
    citation := "s. 9(2)"
    pdfFile  := keaPdf
    pdfPage  := 5
    verbatim := "(2) No person whose godown has been registered under clause (c) of sub‑section (1) shall store any essential article in any place other than the godown so registered." }

/-- Once a trader's godown is registered under s. 9(1)(c), storage elsewhere is barred (s. 9(2)). -/
def keaStorageLawful (godownRegistered storedInRegisteredGodown : Bool) : Bool :=
  !godownRegistered || storedInRegisteredGodown

/-- Verbatim text: Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 ss. 11,
12, 13 (Federal/Provincial Government exemption; Commissioner's notified exemption power; penalty
and procedure incorporated by reference to Hoarding and Black Market Act, 1948 s. 3). -/
def keaExemptAndPenaltyText : StatutoryText :=
  { act      := "Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 (XXVII of 1953)"
    citation := "ss. 11, 12, 13"
    pdfFile  := keaPdf
    pdfPage  := 6
    verbatim := "The provisions of this Act shall not apply to the purchase, storage or distribution of any essential article by or on behalf of the Federal Government or any Provincial Government. | 12. Power to exempt. The Commissioner may, by notification, exempt any person or class of persons from all or any of the provisions of this Act, subject to such conditions, if any, as may be specified in the notification. | 13. Penalty and procedure, etc. If any person contravenes any of the provisions of this Act or any rule made thereunder, direction or order issued under any such provision he shall be deemed to have committed the offence of hoarding or, as the case may be, of dealing in the black market, under section 3 of the Hoarding and Black Market Act, 1948, (XXIX of 1948), and all the provisions of that Act, shall apply to such contravention as if such contravention were an offence under that Act." }

/-- The Act's provisions do not apply to a transaction (a) for purchase, storage or distribution by
or on behalf of the Federal Government or any Provincial Government (s. 11), or (b) by a person whom
the Commissioner has exempted by notification under s. 12 from the provisions in question
(`exemptedByCommissionerUnderSec12`, subject to the notification's conditions). -/
def keaActAppliesToTransaction (byOrOnBehalfOfFedOrProvGovt exemptedByCommissionerUnderSec12 : Bool) :
    Bool :=
  !byOrOnBehalfOfFedOrProvGovt && !exemptedByCommissionerUnderSec12

inductive PenaltySourceKind where
  | selfContained (band : SentenceBand)
  | incorporatedFromHoardingAct1948S3
  deriving Repr

/-- Section 13 of Act XXVII of 1953 defines NO self-contained imprisonment/fine ceiling, summary
trial rule, or cognizance gate: it incorporates s. 3 and all provisions of the Hoarding and Black
Market Act, 1948 (XXIX of 1948) by reference. -/
def keaPenaltySource : PenaltySourceKind := .incorporatedFromHoardingAct1948S3

/-- Exact properties of Karachi Essential Articles Act ss. 2(b), 4(1), 5, 8, 9(2), 11, 12. -/
theorem kea_controls_and_exemptions :
    keaIsEssentialArticle true false = true ∧
    keaIsEssentialArticle true true = false ∧
    keaTransactionPriceLawful 100 100 = true ∧
    keaTransactionPriceLawful 101 100 = false ∧
    keaPossessionLawful 50 50 false false = true ∧
    keaPossessionLawful 51 50 false false = false ∧
    keaPossessionLawful 51 50 true true = true ∧
    keaWithholdingLawful false = false ∧
    keaStorageLawful true false = false ∧
    keaActAppliesToTransaction true false = false ∧
    keaActAppliesToTransaction false true = false ∧
    keaActAppliesToTransaction false false = true := by
  decide +kernel

/-- Universal price and possession bounds under Karachi Essential Articles Act ss. 4(1), 5(1)–(2):
any price above the fixed maximum is unlawful, and any newly acquired excess above the notified
possession cap (not held on notification date) is unlawful. -/
theorem keaPrice_and_possession_universal {p m q c : Nat} (hp : m < p) (hq : c < q) :
    keaTransactionPriceLawful p m = false ∧
    keaPossessionLawful q c false true = false :=
  ⟨decide_eq_false (Nat.not_le_of_gt hp),
   by show (decide (q ≤ c) || (false && true)) = false
      rw [decide_eq_false (Nat.not_le_of_gt hq)]; rfl⟩

/-! ============================================================================
## 10. West Pakistan National Calamities (Prevention and Relief) Act, 1958 (W.P. Act XXXIII of 1958)
============================================================================ -/

/-- Verbatim text: West Pakistan National Calamities (Prevention and Relief) Act, 1958 ss. 1(2),
3, 3-A(1)–(2) (extent, calamity-affected area declaration, Relief Commissioner CrPC s. 144 powers). -/
def ncExtentAndDeclText : StatutoryText :=
  { act      := "West Pakistan National Calamities (Prevention and Relief) Act, 1958 (W.P. Act XXXIII of 1958)"
    citation := "ss. 1(2), 3, 3-A(1)–(2)"
    pdfFile  := ncPdf
    pdfPage  := 2
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the Tribal Areas. | Whenever the Province or any part thereof is affected or threatened by flood, famine, locust or any other pest, hailstorm, fire, epidemic or any other calamity which, in the opinion of Government, warrants action under this Act, Government may, by notification, declare the whole or any part of the Province, as the case may be, as calamity-affected area. | Government may confer on the Relief Commissioner for the whole or part of the Province__ (i) the powers of a Magistrate of the First Class under section 144 of the Code of Criminal Procedure, 1898" }

/-- Territorial extent (s. 1(2): West Pakistan except Tribal Areas) and s. 3-A(2)(i) conferral
of First Class Magistrate CrPC s. 144 powers on the Relief Commissioner. -/
def ncApplies (inWestPakistan inTribalAreas : Bool) : Bool :=
  inWestPakistan && !inTribalAreas

def ncReliefCommissionerS144Conferred (notifiedByGovt : Bool) : Bool := notifiedByGovt

/-- Verbatim text: West Pakistan National Calamities (Prevention and Relief) Act, 1958 s. 4(2)
(clauses (a)–(j), prior Government approval for (i)–(j), 1-year compensation payment proviso for
(b)–(i), and calamity-area territorial restriction proviso for (a), (f), (g), (h)). -/
def ncPowersAndProvisosText : StatutoryText :=
  { act      := "West Pakistan National Calamities (Prevention and Relief) Act, 1958 (W.P. Act XXXIII of 1958)"
    citation := "s. 4(2)"
    pdfFile  := ncPdf
    pdfPage  := 3
    verbatim := "(a) to evacuate or segregate population ; (b) to requisition buldozers, tractors, motor vehicles, carts, carriages, boats and other means of transport by air, land or water, and beasts of burden ; (c) to require the residents to declare surplus stocks of food, fodder, fire-wood, clothing and beddings and to requisition all or any of these articles; (d) to requisition building materials ; (e) to requisition any building or land ; (f) to demolish any building or other structure ; (g) to conscript labour ; (h) to direct any person to abstain from a certain act or to take certain order with regard to certain property in his possession or under his management ; and after approval of the Government- (i) to acquire any land ; or (j) to remit in whole or part any Government dues payable by any person or in respect of any property affected by the calamity: Provided that with respect to the powers conferred by clauses (b), (c), (d), (e), (f), (g), (h) and (i) of this sub-section | shall be entitled to reasonable compensation | and such compensation shall be paid within one year from the day it falls due: Provided further that the powers conferred by clauses (a), (f), (g) and (h) of this sub-section shall be exercised by the Relief Commissioner only within the area or areas declared as calamity-affected under section 3." }

inductive NcPower where
  | evacuateOrSegregate_a
  | requisitionTransport_b
  | requisitionSurplusStocks_c
  | requisitionBuildingMaterials_d
  | requisitionBuildingOrLand_e
  | demolishStructure_f
  | conscriptLabour_g
  | propertyDirection_h
  | acquireLand_i
  | remitGovtDues_j
  deriving Repr

/-- Clauses of s. 4(2) requiring prior approval of the Government: `(i)` and `(j)` only. -/
def ncRequiresGovtApproval : NcPower → Bool
  | .acquireLand_i => true
  | .remitGovtDues_j => true
  | _ => false

/-- Clauses of s. 4(2) entitling affected persons to reasonable compensation under the First
Proviso: `(b)` through `(i)` (excluding `(a)` evacuation and `(j)` remission of dues). -/
def ncEntitlesCompensation : NcPower → Bool
  | .evacuateOrSegregate_a => false
  | .remitGovtDues_j => false
  | _ => true

/-- Clauses of s. 4(2) restricted by the Second Proviso strictly to areas declared calamity-affected
under s. 3: `(a)`, `(f)`, `(g)`, and `(h)` (requisition powers `(b)–(e)` and Govt-approved
`(i)–(j)` may reach outside the declared area). -/
def ncRestrictedToDeclaredArea : NcPower → Bool
  | .evacuateOrSegregate_a => true
  | .demolishStructure_f => true
  | .conscriptLabour_g => true
  | .propertyDirection_h => true
  | _ => false

/-- Lawfulness of exercising a s. 4(2) emergency power given Government approval and location. -/
def ncExercisePowerLawful (p : NcPower) (hasGovtApproval inDeclaredCalamityArea : Bool) : Bool :=
  (!ncRequiresGovtApproval p || hasGovtApproval) &&
  (!ncRestrictedToDeclaredArea p || inDeclaredCalamityArea)

/-- Compensation payment clock under s. 4(2) First Proviso: **within 1 calendar year (12 months)**
from the day compensation falls due. -/
def ncCompensationTimely (dueDate paidDate : Date) : Bool :=
  withinCalendarMonths dueDate paidDate 12

/-- Exact taxonomy of s. 4(2) powers and 1-year compensation clock. -/
theorem ncPowers_taxonomy_and_compensation_clock :
    ncExercisePowerLawful .requisitionTransport_b false false = true ∧
    ncExercisePowerLawful .conscriptLabour_g false false = false ∧
    ncExercisePowerLawful .conscriptLabour_g false true = true ∧
    ncExercisePowerLawful .acquireLand_i false true = false ∧
    ncExercisePowerLawful .acquireLand_i true false = true ∧
    ncEntitlesCompensation .evacuateOrSegregate_a = false ∧
    ncEntitlesCompensation .remitGovtDues_j = false ∧
    ncEntitlesCompensation .conscriptLabour_g = true ∧
    ncEntitlesCompensation .acquireLand_i = true ∧
    ncCompensationTimely ⟨2024, 5, 10⟩ ⟨2025, 5, 10⟩ = true ∧
    ncCompensationTimely ⟨2024, 5, 10⟩ ⟨2025, 5, 11⟩ = false := by
  decide +kernel

/-- Verbatim text: West Pakistan National Calamities (Prevention and Relief) Act, 1958 s. 5
(direct requisition of services of Government employees within calamity-affected area). -/
def ncOfficialRequisitionText : StatutoryText :=
  { act      := "West Pakistan National Calamities (Prevention and Relief) Act, 1958 (W.P. Act XXXIII of 1958)"
    citation := "s. 5"
    pdfFile  := ncPdf
    pdfPage  := 4
    verbatim := "The Relief Commissioner may, for the purposes of this Act, directly requisition the services of any employee of the Government within the calamity-affected area, after consultation with the official superior of his Department, as far as practicable, and the person to whom the requisition is addressed shall comply with it as if it were an order passed by the Government or, as the case may be, by his official superiors." }

/-- Direct requisition of Government employees under s. 5 is limited to employees within the
declared calamity-affected area. -/
def ncOfficialRequisitionPermitted (isGovtEmployee withinCalamityArea : Bool) : Bool :=
  isGovtEmployee && withinCalamityArea

/-- Verbatim text: West Pakistan National Calamities (Prevention and Relief) Act, 1958 ss. 4(3)
proviso, 6(1)–(3), 7(1), 8(1)–(2) (property-return refund less depreciation; PPC s. 188 penalty;
cognizable & summary trial; Gazetted Officer delegation floor; rule-prescribed revision time). -/
def ncReturnPenaltyDelegationText : StatutoryText :=
  { act      := "West Pakistan National Calamities (Prevention and Relief) Act, 1958 (W.P. Act XXXIII of 1958)"
    citation := "ss. 4(3) proviso, 6(1)–(3), 7(1), 8(2)"
    pdfFile  := ncPdf
    pdfPage  := 4
    verbatim := "Provided that when the purpose for which the property was requisitioned has been served it may, at his request be returned to the owner after the compensation paid to him has been refunded by him less the depreciation charges. | Any person who fails to comply with an order passed by the Relief Commissioner or any other person authorised to pass an order under this Act or the rules thereunder shall be deemed to have disobeyed a direction so as to be liable for punishment under section 188 of the Pakistan Penal Code, 1860 (XLV of 1860). | Every offence punishable under this Act shall, within the meaning of the Code of Criminal Procedure, 1898 (V of 1898), be cognizable and may be tried in accordance with the procedure prescribed by that Code for summary trials. | The Relief Commissioner may in areas declared as calamity-affected under section 3, by an order in writing, direct that all or any of his powers under this Act, shall in relation to such matters, and subject to such conditions, if any, as may be specified in the order, also be exercised by such officer, not below the rank of a Gazetted Officer | The Government shall, by rules, prescribe the class of cases and the manner in which and the time within which orders made under this Act shall be liable to revision by the Government." }

/-- Verbatim text: Pakistan Penal Code, 1860 s. 188 (as amended by Ord. LXXXVI of 2002, s. 2 &
Sch. I — incorporated by W.P. National Calamities Act, 1958 s. 6(1)). -/
def ppcS188Text : StatutoryText :=
  { act      := "Pakistan Penal Code, 1860 (XLV of 1860)"
    citation := "s. 188"
    pdfFile  := ppcPdf
    pdfPage  := 79
    verbatim := "if such disobedience causes or tends to cause obstruction, annoyance or injury, or risk of obstruction, annoyance or injury, to any persons lawfully employed, be punished with simple imprisonment for a term which may extend to one month or with fine which may extend to six hundred rupees, or with both | and if such disobedience causes or tends to cause danger to human life, health or safety, or causes or tends to cause a riot or affray, shall be punished with imprisonment of either description for a term which may extend to six months, or with fine which may extend to three thousand rupees, or with both." }

/-- Refund payable by owner requesting return of requisitioned property under s. 4(3) Proviso:
`compensationPaid - depreciationCharges`. -/
def ncReturnRefund (compensationPaid depreciationCharges : Nat) : Nat :=
  compensationPaid - depreciationCharges

/-- Exact identity for s. 4(3) Proviso: `refund + min depreciation compensation = compensation`. -/
theorem ncReturnRefund_identity (comp depr : Nat) :
    ncReturnRefund comp depr + min depr comp = comp := by
  unfold ncReturnRefund
  match Nat.decLe depr comp with
  | isTrue hle =>
    rw [Nat.min_def, if_pos hle]
    exact z_sub_add_cancel hle
  | isFalse hnot =>
    have hlt : comp < depr := Nat.lt_of_not_ge hnot
    have hle : comp ≤ depr := Nat.le_of_lt hlt
    rw [Nat.min_def, if_neg hnot, z_sub_zero_of_le hle, Nat.zero_add]

/-- Tier-1 PPC s. 188 band (incorporated via s. 6(1)): **simple** imprisonment up to **1 month**,
or fine up to **Rs. 600** (per Ord. LXXXVI of 2002), or both. PPC s. 188 picks the tier by the harm
element of the disobedience. Tier 1 applies where it "causes or tends to cause obstruction,
annoyance or injury, or risk of obstruction, annoyance or injury, to any persons lawfully
employed"; Tier 2 applies where it "causes or tends to cause danger to human life, health or
safety, or ... a riot or affray". -/
def ncPpc188Tier1Band : SentenceBand :=
  { unit        := .months
    maxTerm     := 1
    maxFine     := some 600
    description := .simpleOnly
    mode        := .eitherOrBoth }

/-- Tier-2 PPC s. 188 band (danger to human life/health/safety or riot/affray, incorporated via
s. 6(1)): imprisonment of **either description** up to **6 months**, or fine up to **Rs. 3,000**
(per Ord. LXXXVI of 2002), or both. -/
def ncPpc188Tier2Band : SentenceBand :=
  { unit        := .months
    maxTerm     := 6
    maxFine     := some 3000
    description := .eitherDescription
    mode        := .eitherOrBoth }

/-- Delegation gate under s. 7(1): requires a declared calamity-affected area, a written order,
and a delegatee not below Gazetted Officer rank. -/
def ncDelegationLawful (inDeclaredArea writtenOrder isGazettedOrAbove : Bool) : Bool :=
  inDeclaredArea && writtenOrder && isGazettedOrAbove

/-- Exact PPC s. 188 tier distinction (Tier 1 rejects rigorous imprisonment; Tier 2 permits
rigorous imprisonment up to 6 months and fine up to Rs. 3,000). -/
theorem ncPpc188_tier_boundaries :
    sentenceLawful ncPpc188Tier1Band 1 .simple 600 true = true ∧
    sentenceLawful ncPpc188Tier1Band 1 .rigorous 0 true = false ∧
    sentenceLawful ncPpc188Tier1Band 0 .simple 601 true = false ∧
    sentenceLawful ncPpc188Tier2Band 6 .rigorous 3000 true = true ∧
    sentenceLawful ncPpc188Tier2Band 7 .simple 0 true = false ∧
    sentenceLawful ncPpc188Tier2Band 0 .simple 3001 true = false := by
  decide +kernel

/-- Universal PPC s. 188 Tier-1 simple-only guard (no positive rigorous imprisonment is ever
lawful under Tier 1), plus s. 5 employee requisition and s. 7(1) Gazetted Officer delegation gate. -/
theorem ncDelegation_and_tier1_simple_only {t : Nat} (ht : 0 < t) (f : Nat) (e : Bool) :
    sentenceLawful ncPpc188Tier1Band t .rigorous f e = false ∧
    ncOfficialRequisitionPermitted true true = true ∧
    ncOfficialRequisitionPermitted true false = false ∧
    ncDelegationLawful true true true = true ∧
    ncDelegationLawful true true false = false ∧
    ncDelegationLawful false true true = false :=
  ⟨sentenceLawful_simpleOnly_rejects_rigorous ncPpc188Tier1Band rfl ht f e,
   rfl, rfl, rfl, rfl, rfl⟩

/-- Verbatim text: West Pakistan National Calamities (Prevention and Relief) Act, 1958 s. 10
(bar to action / court ouster). -/
def ncOusterText : StatutoryText :=
  { act      := "West Pakistan National Calamities (Prevention and Relief) Act, 1958 (W.P. Act XXXIII of 1958)"
    citation := "s. 10"
    pdfFile  := ncPdf
    pdfPage  := 5
    verbatim := "No order made under this Act shall be called in question in any court and no civil or criminal proceeding shall be instituted against any person for anything done or purported to have been done, or intended to be done in good faith under this Act" }

/-- The s. 10 ouster covers questioning an order made under the Act, and civil or criminal
proceedings against a person for anything done, purported or intended to be done in good faith
under the Act (`questionsOrderOrSuesForGoodFaithAct`). It does not bar the trial of an offence under
s. 6 (PPC s. 188), and never bars High Court Art. 199 writ jurisdiction. -/
def ncCourtBarred (questionsOrderOrSuesForGoodFaithAct : Bool) (forum : JudicialForum) : Bool :=
  ousterBarsForum questionsOrderOrSuesForGoodFaithAct forum

/-! ============================================================================
## 11. West Pakistan Prohibition of Opium Smoking Ordinance, 1960 (W.P. Ord. II of 1960)
============================================================================ -/

/-- Verbatim text: West Pakistan Prohibition of Opium Smoking Ordinance, 1960 ss. 1(2), 2(b)
(West Pakistan except tribal Areas extent; Excise officer rank floor = Sub-Inspector). -/
def osExtentAndOfficerText : StatutoryText :=
  { act      := "West Pakistan Prohibition of Opium Smoking Ordinance, 1960 (W.P. Ord. II of 1960)"
    citation := "ss. 1(2), 2(b)"
    pdfFile  := osPdf
    pdfPage  := 3
    verbatim := "(2) It extends to the whole of the Province of West Pakistan, except the tribal Areas. | “excise officer” means an officer of the Excise Department not below the rank of a Sub-Inspector;" }

inductive ExciseRank where
  | constable
  | headConstable
  | assistantSubInspector
  | subInspector
  | inspector
  | superintendent
  deriving Repr

def ExciseRank.level : ExciseRank → Nat
  | .constable => 1
  | .headConstable => 2
  | .assistantSubInspector => 3
  | .subInspector => 4
  | .inspector => 5
  | .superintendent => 6

/-- Territorial extent (s. 1(2): West Pakistan except tribal Areas) and s. 2(b) Excise officer
rank floor (**not below Sub-Inspector**). -/
def osApplies (inWestPakistan inTribalAreas : Bool) : Bool :=
  inWestPakistan && !inTribalAreas

def osQualifiesAsExciseOfficer (r : ExciseRank) : Bool :=
  decide (4 ≤ r.level)

/-- Excise officer rank floor under s. 2(b): Sub-Inspector and higher qualify; Constable, Head
Constable, and Assistant Sub-Inspector do not. -/
theorem osExciseRank_floor :
    osQualifiesAsExciseOfficer .constable = false ∧
    osQualifiesAsExciseOfficer .headConstable = false ∧
    osQualifiesAsExciseOfficer .assistantSubInspector = false ∧
    osQualifiesAsExciseOfficer .subInspector = true ∧
    osQualifiesAsExciseOfficer .inspector = true ∧
    osQualifiesAsExciseOfficer .superintendent = true := by
  decide +kernel

/-- Verbatim text: West Pakistan Prohibition of Opium Smoking Ordinance, 1960 ss. 3, 4, 5, 6, 7, 8,
9 (flat single-person prohibition — no `≥ 2` assembly and no first/repeat tier; 4 penalty clauses;
appliance presumption; day/night search warrants for ss. 4–6 only). -/
def osOffencesAndWarrantText : StatutoryText :=
  { act      := "West Pakistan Prohibition of Opium Smoking Ordinance, 1960 (W.P. Ord. II of 1960)"
    citation := "ss. 3, 4, 5, 6, 7, 8, 9"
    pdfFile  := osPdf
    pdfPage  := 4
    verbatim := "No person shall manufacture, possess or smoke opium, or possess any implement or apparatus used, or capable of being used, exclusively for the manufacture of opium, or any pipe or utensil for smoking opium. 4. Offences and punishments. Whoever contravenes the provisions of section 3 of this Ordinance, shall be punished with simple or rigorous imprisonment for a term which may extend to two years or with fine which may extend to two thousand rupees or with both. 5. Penalty when owner fails to give notice of use of place for opium. | shall be punished with fine which may extend to five hundred rupees. 6. Penalty for keeping or using a place used for opium smoking. | shall be punished with simple or rigorous imprisonment for a term which may extend to one year, or with fine which may extend to one thousand rupees, or with both. 7. Penalty for offences not otherwise provided for. | with a fine which may extend to two hundred rupees. | Whenever any person is found in possession of any pipes or utensils ordinarily used for opium smoking or of any apparatus used in the manufacture of opium, it shall be presumed, unless the contrary is proved, that he has manufactured or smoked opium. 9. Search warrants and powers to search. If a Collector, a District Magistrate, a SubDivisional Magistrate or a Magistrate of the first class, upon information received and after such inquiry, if any, as he considers necessary, has reason to believe that any place is being or is likely to be used for the commission of an offence punishable under section 4,5 or 6 he may issue a warrant to an excise officer authorising him__ (a) to enter and search such place by day or night" }

/-- Single-person prohibition under s. 3: even 1 person smoking/possessing/manufacturing commits an
offence (s. 3 of W.P. Ord. II of 1960 prints no `≥ 2` smoking-assembly requirement). -/
def osS3OffenceTriggered (personsPresent : Nat) (smokedOrPossessedOpiumOrAppliance : Bool) : Bool :=
  decide (1 ≤ personsPresent) && smokedOrPossessedOpiumOrAppliance

/-- For ANY `n ≥ 1` persons smoking/possessing/manufacturing opium or prohibited appliances, s. 3
is triggered (no `≥ 2` smoking-assembly threshold exists in W.P. Ord. II of 1960). -/
theorem osS3_single_person_universal {n : Nat} (hn : 1 ≤ n) :
    osS3OffenceTriggered n true = true := by
  show (decide (1 ≤ n) && true) = true
  rw [decide_eq_true hn]; rfl

/-- Section 4 band (s. 3 contravention): simple or rigorous imprisonment up to **2 years**, or
fine up to **Rs. 2,000**, or both (flat ceiling; no repeat-offender enhancement). -/
def osS4Band : SentenceBand :=
  { unit        := .years
    maxTerm     := 2
    maxFine     := some 2000
    description := .eitherDescription
    mode        := .eitherOrBoth }

/-- Section 6 band (keeping/using/managing opium-smoking place): simple or rigorous imprisonment up
to **1 year**, or fine up to **Rs. 1,000**, or both. -/
def osS6Band : SentenceBand :=
  { unit        := .years
    maxTerm     := 1
    maxFine     := some 1000
    description := .eitherDescription
    mode        := .eitherOrBoth }

/-- Section 5 band (owner/occupier/manager failing to give earliest possible notice): fine-only up
to **Rs. 500**. -/
def osS5Band : SentenceBand :=
  { unit        := .years
    maxTerm     := 0
    maxFine     := some 500
    description := .unstated
    mode        := .fineOnly }

/-- Section 7 band (residual contravention/intentional omission): fine-only up to **Rs. 200**. -/
def osS7Band : SentenceBand :=
  { unit        := .years
    maxTerm     := 0
    maxFine     := some 200
    description := .unstated
    mode        := .fineOnly }

inductive OsOffenceSection where
  | s4 | s5 | s6 | s7
  deriving Repr

inductive OsWarrantIssuer where
  | collector
  | districtMagistrate
  | subDivisionalMagistrate
  | firstClassMagistrate
  | secondOrThirdClassMagistrate
  deriving Repr

/-- Section 9 search warrant validity: issuer must be Collector, DM, SDM, or First Class
Magistrate; directed to an Excise officer (`≥ Sub-Inspector`); strictly for **ss. 4, 5, or 6**
(NOT residual s. 7); valid by day or night. -/
def osWarrantValid (issuer : OsWarrantIssuer) (recipient : ExciseRank) (sec : OsOffenceSection)
    (_isNight : Bool) : Bool :=
  (match issuer with | .secondOrThirdClassMagistrate => false | _ => true) &&
  osQualifiesAsExciseOfficer recipient &&
  (match sec with | .s7 => false | _ => true)

/-- Strict 4-tier penalty hierarchy (`s. 4 > s. 6 > s. 5 > s. 7`), single-person prohibition, and
s. 9 warrant boundaries. -/
theorem os_penalties_hierarchy_and_warrant :
    osS3OffenceTriggered 1 true = true ∧
    sentenceLawful osS4Band 2 .rigorous 2000 true = true ∧
    sentenceLawful osS4Band 3 .simple 0 true = false ∧
    sentenceLawful osS6Band 1 .simple 1000 true = true ∧
    sentenceLawful osS6Band 2 .simple 0 true = false ∧
    sentenceLawful osS5Band 0 .simple 500 true = true ∧
    sentenceLawful osS5Band 1 .simple 0 true = false ∧
    sentenceLawful osS7Band 0 .simple 200 true = true ∧
    sentenceLawful osS7Band 0 .simple 201 true = false ∧
    osWarrantValid .firstClassMagistrate .subInspector .s4 true = true ∧
    osWarrantValid .firstClassMagistrate .assistantSubInspector .s4 false = false ∧
    osWarrantValid .firstClassMagistrate .subInspector .s7 false = false ∧
    osWarrantValid .secondOrThirdClassMagistrate .subInspector .s4 false = false := by
  decide +kernel

/-- Verbatim text: West Pakistan Prohibition of Opium Smoking Ordinance, 1960 ss. 10(1)–(2), 13,
15, 16 (warrantless search with prior recorded reasons; mandatory bail; mandatory appliance
confiscation/destruction; First Class Magistrate exclusivity among Magistrates). -/
def osWarrantlessBailForumText : StatutoryText :=
  { act      := "West Pakistan Prohibition of Opium Smoking Ordinance, 1960 (W.P. Ord. II of 1960)"
    citation := "ss. 10(1)–(2), 13, 15, 16"
    pdfFile  := osPdf
    pdfPage  := 5
    verbatim := "Whenever an excise officer has reason to believe that an offence punishable under section 4,5 or 6 has been, is being or is about to be committed in any place and that a search warrant under section 9 cannot be obtained without affording the offender an opportunity of escape or of concealing evidence of the offence, he may, at any time, after recording his reasons, take such action as he could have taken if a warrant in respect of the said offence had been issued to him under section 9. (2) The excise officer taking any action under sub-section (1) shall, as soon as possible, intimate in writing the action taken and the grounds of his belief to the Magistrate having jurisdiction in the place. | When any person arrested under this Ordinance is prepared to furnish bail, he shall be released on bail | Any implement or apparatus used or capable of being used exclusively for the manufacture of opium and any pipe or utensil for smoking opium, wherever found, shall be confiscated and destroyed under the orders of a Magistrate having jurisdiction in the area where such implement, apparatus, pipe or utensil is found. 16. Offences to be triable by first class Magistrate only. No Magistrate other than a Magistrate of the first class shall try any offence punishable under this Ordinance." }

/-- Warrantless search under s. 10(1)–(2): requires Excise officer (`≥ Sub-Inspector`), offence
under s. 4/5/6 (NOT s. 7), escape/concealment urgency, **prior recording of reasons**, and written
intimation to the jurisdictional Magistrate. -/
def osWarrantlessSearchLawful (officer : ExciseRank) (sec : OsOffenceSection)
    (escapeOrConcealRisk reasonsRecordedBeforehand intimatedMagistrateInWriting : Bool) : Bool :=
  osQualifiesAsExciseOfficer officer &&
  (match sec with | .s7 => false | _ => true) &&
  escapeOrConcealRisk && reasonsRecordedBeforehand && intimatedMagistrateInWriting

/-- Mandatory bail under s. 13: an arrested person prepared to furnish bail must be released on
bail (or own bond at officer's discretion). Mandatory confiscation & destruction under s. 15 applies
to exclusive manufacturing implements/apparatus and smoking pipes/utensils (noting that the body
of s. 15 omits the word "opium" despite the section heading). -/
def osBailReleaseRequired (arrestedUnderOrd preparedToFurnishBail : Bool) : Bool :=
  arrestedUnderOrd && preparedToFurnishBail

def osApplianceConfiscationRequired (isExclusiveManufactureOrSmokingAppliance : Bool) : Bool :=
  isExclusiveManufactureOrSmokingAppliance

/-- Court forum under s. 16: `"No Magistrate other than a Magistrate of the first class shall try
any offence punishable under this Ordinance"` — excludes 2nd and 3rd class Magistrates, permits a
First Class Magistrate, and does NOT oust superior courts (Sessions / High Court), which are not
Magistrates. -/
def osForumPermitted (c : TrialCourt) : Bool :=
  courtAtLeastFirstClass c

/-- Warrantless search safeguards, mandatory bail (s. 13), mandatory appliance confiscation (s. 15),
and s. 16 court-forum precision (superior courts preserved!). -/
theorem os_warrantless_and_forum_properties :
    osWarrantlessSearchLawful .subInspector .s6 true true true = true ∧
    osWarrantlessSearchLawful .subInspector .s6 true false true = false ∧
    osWarrantlessSearchLawful .subInspector .s7 true true true = false ∧
    osBailReleaseRequired true true = true ∧
    osApplianceConfiscationRequired true = true ∧
    osForumPermitted .magistrateFirstClass = true ∧
    osForumPermitted .sessionsCourt = true ∧
    osForumPermitted .highCourt = true ∧
    osForumPermitted .magistrateSecondClass = false ∧
    osForumPermitted .magistrateThirdClass = false := by
  decide +kernel

/-! ============================================================================
## 12. Poisons Act, 1919 (XII of 1919)
============================================================================ -/

/-- Verbatim text: Poisons Act, 1919 ss. 1(2), 2(1) (whole of Pakistan extent; Provincial
Government regulation of possession for sale and wholesale/retail sale). -/
def paExtentAndS2Text : StatutoryText :=
  { act      := "Poisons Act, 1919 (XII of 1919)"
    citation := "ss. 1(2), 2(1)"
    pdfFile  := paPdf
    pdfPage  := 2
    verbatim := "(2) It extends to the whole of Pakistan. | the Provincial Government may by rule regulate within the whole or any part of the territories under its administration the possession for sale and the sale, whether wholesale or retail, of any specified poison." }

/-- Territorial application: whole of Pakistan (substituted by Ord. XXI of 1960 w.e.f. 14 October
1955). -/
def paApplies (inPakistan : Bool) : Bool := inPakistan

/-- Verbatim text: Poisons Act, 1919 ss. 3, 4(1)–(2), 6(1) (Federal importation control; Provincial
local-area possession rules with 1-year / Rs. 1,000 / both + confiscation; s. 6(1) first conviction
3 months / Rs. 500 vs. second/subsequent conviction **6 months** / Rs. 1,000). -/
def paImportPossessionPenaltyText : StatutoryText :=
  { act      := "Poisons Act, 1919 (XII of 1919)"
    citation := "ss. 3, 4(1)–(2), 6(1)"
    pdfFile  := paPdf
    pdfPage  := 3
    verbatim := "The Federal Government may, by notification in the official Gazette, prohibit, except under and in accordance with the conditions of a licence, the importation into Pakistan across any customs frontier defined by the Federal Government of any specified poison, and may by rule regulate the grant of licences. | 4. Power to regulate possession of any poison in certain areas.___(1) The Provincial Government * * * may by rule regulate the possession of any specified poison in any local area in which the use of such poison for the purpose of committing murder or mischief by poisoning cattle appears to it to be of such frequent occurrence as to render restrictions on the possession thereof desirable. (2) In making any rule under sub-section (1), the Provincial Government may direct that any breach thereof shall be punishable with imprisonment for a term which may extend to one year, or with fine which may extend to one thousand rupees, or with both, together with confiscation of the poison in respect of which the breach has been committed, and of the vessels, packages or coverings in which the same is found. | 6. Penalty for unlawful importation, etc.___(1) Whoever(a) commits a breach of any rule made under section 2, or (b) imports * * * without a licence into Pakistan across a customs frontier defined by the Federal Government any poison the importation of which is for the time being restricted under section 3, or (c) breaks any condition of a licence for the importation of any poison granted to him under section 3, shall be punishable,___ (i) on a first conviction, with imprisonment for a term which may extend to three months, or with fine which may extend to five hundred rupees, or with both, and (ii) on a second or subsequent conviction, with imprisonment for a term which may extend to six months, or with fine which may extend to one thousand rupees, or with both." }

inductive PaGovtLevel where
  | federal
  | provincial
  deriving Repr

inductive PaRuleSubject where
  | saleOrPossessionForSaleS2
  | customsImportationS3
  | localAreaMurderCattlePossessionS4
  deriving Repr

/-- Statutory Federal/Provincial regulatory competence under ss. 2, 3, 4, 8(1). -/
def paCompetentGovernment : PaRuleSubject → PaGovtLevel
  | .customsImportationS3 => .federal
  | .saleOrPossessionForSaleS2 => .provincial
  | .localAreaMurderCattlePossessionS4 => .provincial

/-- Maximum penalty band under s. 4(2) (breach of Provincial local-area possession rule where
murder or cattle-poisoning is frequent): imprisonment up to **12 months (1 year)**, or fine up to
**Rs. 1,000**, or both (plus mandatory confiscation of poison and vessels/packages/coverings). -/
def paS4PossessionBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 12
    maxFine     := some 1000
    description := .unstated
    mode        := .eitherOrBoth }

/-- Section 6(1)(i) band (**first conviction** for s. 2 sale-rule breach or s. 3 import offence):
imprisonment up to **3 months**, or fine up to **Rs. 500**, or both. -/
def paS6FirstBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 3
    maxFine     := some 500
    description := .unstated
    mode        := .eitherOrBoth }

/-- Section 6(1)(ii) band (**second or subsequent conviction** for s. 2 or s. 3 offence):
imprisonment up to **6 months** (NOT 1 year!), or fine up to **Rs. 1,000**, or both. -/
def paS6SubsequentBand : SentenceBand :=
  { unit        := .months
    maxTerm     := 6
    maxFine     := some 1000
    description := .unstated
    mode        := .eitherOrBoth }

/-- Selects the applicable s. 6(1) band by number of prior convictions (`0` = first conviction;
`≥ 1` = second or subsequent conviction). -/
def paS6BandForPriors (priorConvictions : Nat) : SentenceBand :=
  if decide (priorConvictions = 0) then paS6FirstBand else paS6SubsequentBand

/-- **Exact Poisons Act sentencing hierarchy:** s. 6(1)(ii) doubles s. 6(1)(i) (`6 months /
Rs. 1,000` vs. `3 months / Rs. 500`), while a *first-time* local-area possession breach under
s. 4(2) (`12 months / Rs. 1,000`) doubles even a *repeat* conviction under s. 6(1)(ii)! -/
theorem pa_s4_vs_s6_hierarchy :
    paS4PossessionBand.maxTerm = 2 * paS6SubsequentBand.maxTerm ∧
    paS6SubsequentBand.maxTerm = 2 * paS6FirstBand.maxTerm ∧
    sentenceLawful (paS6BandForPriors 0) 3 .simple 500 true = true ∧
    sentenceLawful (paS6BandForPriors 0) 4 .simple 0 true = false ∧
    sentenceLawful (paS6BandForPriors 0) 0 .simple 501 true = false ∧
    sentenceLawful (paS6BandForPriors 1) 6 .rigorous 1000 true = true ∧
    sentenceLawful (paS6BandForPriors 1) 7 .simple 0 true = false ∧
    sentenceLawful (paS6BandForPriors 1) 0 .simple 1001 true = false ∧
    sentenceLawful paS4PossessionBand 12 .rigorous 1000 true = true ∧
    sentenceLawful paS4PossessionBand 13 .simple 0 true = false := by
  decide +kernel

/-- Universal repeat-conviction rule under s. 6(1)(ii) and Federal/Provincial competence split:
for ANY positive number of prior convictions (`p ≥ 1`), the applicable band is `paS6SubsequentBand`
(6 months / Rs. 1,000, never 1 year); and s. 3 importation belongs exclusively to the Federal
Government while ss. 2 and 4 belong to the Provincial Government. -/
theorem paCompetence_and_repeat_universal {p : Nat} (hp : 0 < p) :
    paS6BandForPriors p = paS6SubsequentBand ∧
    paCompetentGovernment .customsImportationS3 = .federal ∧
    paCompetentGovernment .saleOrPossessionForSaleS2 = .provincial ∧
    paCompetentGovernment .localAreaMurderCattlePossessionS4 = .provincial := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold paS6BandForPriors
  rw [decide_eq_false (fun h : p = 0 => Nat.lt_irrefl 0 (h ▸ hp))]
  rfl

/-- Verbatim text: Poisons Act, 1919 ss. 6(2), 7(1), 8(2), 9(1)–(3) (confiscation; DM/SDM search
warrants; mandatory previous publication of rules; good-faith medical/veterinary saving with
exclusion power; Provincial exemption cannot override s. 3 Federal import control). -/
def paWarrantRulesSavingsText : StatutoryText :=
  { act      := "Poisons Act, 1919 (XII of 1919)"
    citation := "ss. 6(2), 7(1), 8(2), 9(1)–(3)"
    pdfFile  := paPdf
    pdfPage  := 4
    verbatim := "(2) Any poison in respect of which an offence has been committed under this section, together with the vessels, packages or coverings in which the same is found, shall be liable to confiscation. 7. Power to issue search warrants.___(1) The District Magistrate, and the Sub-divisional Magistrate * * *, may issue a warrant for the search of any place in which he has reason to believe or to suspect that any poison is possessed or sold in contravention of this Act or any rule thereunder, or that any poison liable to confiscation under this Act is kept or concealed. | (2) Every power to make rules conferred by this Act shall be subject to the condition of the rules being made after previous publication. | 9. Savings.___(1) Nothing in this Act or in any licence granted or rule made thereunder shall extend to, or interfere with, anything done in good faith in the exercise of his profession as such by a medical or veterinary practitioner. (2) Notwithstanding anything hereinbefore contained, the Provincial Government may * * * by general or special order declare that all or any of the provisions of this Act except section 3 shall be deemed not to apply to any article or class of articles of commerce specified in such order, or to any poison or class of poisons used for any purpose so specified. (3) The authority on which any power to make rules under this Act is conferred may, by general or special order, either wholly or partially(a) exempt from the operation of any such rules, or (b) exclude from the scope of the exemption provided by sub-section (1)" }

/-- Search warrant issuer under s. 7(1): strictly District Magistrate or Sub-divisional Magistrate
(narrower than Opium Smoking Ord. s. 9, which also authorizes Collector and any First Class
Magistrate). -/
def paWarrantIssuerValid : OsWarrantIssuer → Bool
  | .districtMagistrate => true
  | .subDivisionalMagistrate => true
  | _ => false

/-- Rule validity under s. 8(2)–(3): requires previous publication AND Official Gazette publication. -/
def paRuleValid (previousPublicationDone publishedInGazette : Bool) : Bool :=
  previousPublicationDone && publishedInGazette

/-- Good-faith medical/veterinary practitioner saving under s. 9(1), subject to exclusion order
under s. 9(3)(b). -/
def paMedicalVetExempt (isMedOrVetPractitioner goodFaithProfessionalAct
    excludedUnderS9_3b : Bool) : Bool :=
  isMedOrVetPractitioner && goodFaithProfessionalAct && !excludedUnderS9_3b

/-- Provincial commercial exemption under s. 9(2) can never displace Federal customs importation
control under s. 3. -/
def paProvincialExemptionCanOverride : PaRuleSubject → Bool
  | .customsImportationS3 => false
  | _ => true

/-- Exact warrant, previous-publication, and s. 9 saving/federal-import-protection properties. -/
theorem pa_warrant_and_savings_properties :
    paWarrantIssuerValid .districtMagistrate = true ∧
    paWarrantIssuerValid .subDivisionalMagistrate = true ∧
    paWarrantIssuerValid .firstClassMagistrate = false ∧
    paWarrantIssuerValid .collector = false ∧
    paRuleValid true true = true ∧
    paRuleValid false true = false ∧
    paMedicalVetExempt true true false = true ∧
    paMedicalVetExempt true true true = false ∧
    paMedicalVetExempt true false false = false ∧
    paProvincialExemptionCanOverride .customsImportationS3 = false ∧
    paProvincialExemptionCanOverride .saleOrPossessionForSaleS2 = true := by
  decide +kernel

/-! ============================================================================
## 13. Cross-Statute Comparative Theorems
============================================================================ -/

/-- Structured regime comparison record for foodstuffs / essential-articles price-control laws. -/
structure PriceControlRegime where
  karachiOnly                 : Bool
  selfContainedPenalty        : Bool
  selfContainedMaxPrisonYears : Option Nat
  selfContainedCognizanceGate : Bool
  hasSummaryTrialClause       : Bool
  expressGovtPurchaseExempt   : Bool
  expressOrderOusterClause    : Bool
  deriving Repr

/-- West Pakistan Foodstuffs (Control) Act, 1958 (W.P. Act XX of 1958) profile. -/
def wpfRegime : PriceControlRegime :=
  { karachiOnly                 := false
    selfContainedPenalty        := true
    selfContainedMaxPrisonYears := some 3
    selfContainedCognizanceGate := true
    hasSummaryTrialClause       := false
    expressGovtPurchaseExempt   := false
    expressOrderOusterClause    := true }

/-- Karachi Essential Articles (Price Control and Anti-Hoarding) Act, 1953 (XXVII of 1953) profile. -/
def keaRegime : PriceControlRegime :=
  { karachiOnly                 := true
    selfContainedPenalty        := false
    selfContainedMaxPrisonYears := none
    selfContainedCognizanceGate := false
    hasSummaryTrialClause       := false
    expressGovtPurchaseExempt   := true
    expressOrderOusterClause    := false }

/-- **Cross-statute comparison: W.P. Foodstuffs (Control) Act, 1958 vs. Karachi Essential Articles
(Price Control and Anti-Hoarding) Act, 1953.**
Proves every exact structural divergence verified in the two primary-source PDFs:
1. Territorial scope: Karachi Division only (1953 Act s. 1(2)) vs. West Pakistan except Tribal
   Areas (1958 Act s. 1(2)).
2. Penalty mechanism: 1958 Act s. 6(1)/9 is self-contained (3 years / uncapped non-excessive fine /
   forfeiture), whereas 1953 Act s. 13 (not s. 8, which prohibits withholding of sales) delegates
   penalty and procedure entirely to s. 3 of the Hoarding and Black Market Act, 1948.
3. Cognizance & summary trial: 1958 Act s. 10 imposes a self-contained PPC s. 21 public-servant
   written-report gate and contains NO summary-trial clause; 1953 Act delegates both to the 1948
   Act via s. 13.
4. Government exemption & order ouster: 1953 Act s. 11 expressly exempts Federal/Provincial
   Government purchases while lacking a general order-ouster clause (only s. 17 good-faith
   indemnity); 1958 Act s. 11(1) bars questioning any order in Court while lacking an express
   Government-purchase carve-out. -/
theorem foodstuffs_vs_karachi_essential_articles_comparison :
    wpfRegime.karachiOnly = false ∧ keaRegime.karachiOnly = true ∧
    wpfRegime.selfContainedPenalty = true ∧ keaRegime.selfContainedPenalty = false ∧
    wpfRegime.selfContainedMaxPrisonYears = some 3 ∧
    keaRegime.selfContainedMaxPrisonYears = none ∧
    wpfRegime.selfContainedCognizanceGate = true ∧
    keaRegime.selfContainedCognizanceGate = false ∧
    wpfRegime.hasSummaryTrialClause = false ∧
    keaRegime.hasSummaryTrialClause = false ∧
    wpfRegime.expressGovtPurchaseExempt = false ∧
    keaRegime.expressGovtPurchaseExempt = true ∧
    wpfRegime.expressOrderOusterClause = true ∧
    keaRegime.expressOrderOusterClause = false := by
  decide +kernel

/-- **Cross-statute eviction & appeal comparison** across the three land-control / property
eviction statutes:
- Land Control (Karachi Division) Act, 1952 s. 17 and Port Authorities Ordinance, 1962 s. 5(1) share
  an identical **15-day** appeal clock from the order date;
- Port Authorities Ordinance, 1962 s. 4(3) uniquely imposes an absolute **sunset-to-sunrise**
  eviction prohibition and s. 5(2) proviso mandates bilateral hearing on appeal;
- Jammu and Kashmir (Administration of Property) Ordinance, 1961 uniquely fixes a pre-eviction
  notice of **not less than 15 days** (read as 15 clear days), a **minimum 3-month** tenant
  rent-default threshold, a **3-calendar-month** appeal clock from order date (s. 3B), and a
  **30-day** revision clock from order communication (s. 3C). -/
theorem eviction_statutes_cross_comparison (d : Nat) :
    (lckAppealTimely d (d + 15) = palAppealTimely d (d + 15)) ∧
    (lckAppealTimely d (d + 16) = palAppealTimely d (d + 16)) ∧
    (palEvictionLawful d (d + 100) 10 false false true = false) ∧
    (jkSummaryEvictionPermitted d (d + 16) 3 false = true) ∧
    (jkSummaryEvictionPermitted d (d + 15) 3 false = false) ∧
    (jkRevisionTimely d (d + 30) = true ∧ jkRevisionTimely d (d + 31) = false) := by
  have h30 := withinWindow_boundary d 30
  have hjk := jkSummaryEviction_boundaries d
  refine ⟨?_, ?_, palEviction_never_at_night d (d + 100) 10 false false,
          hjk.1, hjk.2.1, h30.1, h30.2⟩
  · show withinWindow d (d + 15) 15 = withinWindow d (d + 15) 15; rfl
  · show withinWindow d (d + 16) 15 = withinWindow d (d + 16) 15; rfl

/-- **Cross-statute search-warrant authority comparison:** every warrant issuer authorised by the
Poisons Act, 1919 s. 7(1) (DM, SDM) is also authorised by the W.P. Prohibition of Opium Smoking
Ordinance, 1960 s. 9 (Collector, DM, SDM, First Class Magistrate), while the converse strictly
fails (Collector and First Class Magistrate are authorised under Opium Smoking s. 9 but NOT under
Poisons Act s. 7(1)). -/
theorem search_warrant_issuer_subset (issuer : OsWarrantIssuer) :
    (paWarrantIssuerValid issuer = true →
      osWarrantValid issuer .subInspector .s4 false = true) ∧
    (osWarrantValid .firstClassMagistrate .subInspector .s4 false = true ∧
      paWarrantIssuerValid .firstClassMagistrate = false) ∧
    (osWarrantValid .collector .subInspector .s4 false = true ∧
      paWarrantIssuerValid .collector = false) := by
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  cases issuer <;> intro h <;> first | rfl | exact Bool.noConfusion h

/-- **Limitation Act overlay: Court vs executive forum.** For the High Court appeal under Graveyards
s. 11, s. 12(2) copying time and the s. 4 reopening day extend the clock. They do not extend the
executive appeals and revision under Land Control s. 17 (Commissioner), Port Authorities s. 5(1)
(DM/ADM), Tolls s. 8(3) (Commissioner) and J&K s. 3C (Federal Government revision). For J&K
s. 3B the outcome depends on whether the notified appellate authority is a Court. Betting Tax
s. 10(2) keeps only its own printed copying-time exclusion. -/
theorem limitation_overlay_court_vs_executive :
    wpgAppealTimelyOverlay ⟨2025, 1, 31⟩ ⟨2025, 3, 5⟩ 10 false none = true ∧
    lckAppealTimelyOverlay 0 20 10 false none = false ∧
    lckAppealTimelyOverlay 0 16 0 true (some 16) = false ∧
    palAppealTimelyOverlay 0 20 10 false none = false ∧
    trbCompAppealTimelyOverlay 0 35 10 false none = false ∧
    jkRevisionTimelyOverlay 0 35 10 false none = false ∧
    jkRevisionTimelyOverlay 0 31 0 true (some 31) = false ∧
    jkAppealTimelyOverlay .court ⟨2025, 1, 31⟩ ⟨2025, 5, 5⟩ 10 false none = true ∧
    jkAppealTimelyOverlay .executiveAuthority ⟨2025, 1, 31⟩ ⟨2025, 5, 5⟩ 10 false none = false ∧
    hbtAppealTimelyOverlay 0 40 10 false none = true ∧
    hbtAppealTimelyOverlay 0 41 10 true (some 41) = false := by
  decide +kernel

/-- **Constitution Art. 199 preservation across the six modeled jurisdictional-ouster clauses:**
Land Control (Karachi Division) Act, 1952 ss. 16–17, Port Authorities Ordinance, 1962 s. 9,
J&K Property Ordinance, 1961 s. 5B(2), W.P. Tolls Ordinance, 1962 s. 17, W.P. Foodstuffs Act, 1958
s. 11(1), and W.P. National Calamities Act, 1958 s. 10 each bar an ordinary civil-court challenge
within its printed subject matter. None bars a proceeding outside that subject matter, and none bars
High Court constitutional writ jurisdiction under Art. 199. The further finality and indemnity
clauses in the printed texts (Port Authorities ss. 5(2), 10; Opium Smoking s. 17; Tolls s. 8(3);
Betting Tax s. 10(3); Graveyards s. 11; Land Control s. 19; J&K s. 5B(1); Foodstuffs s. 13; Karachi
Essential Articles s. 17) are not modeled as ousters. -/
theorem ouster_clauses_preserve_art199_six_modeled :
    (lckCivilCourtBarred true .ordinaryCivilCourt = true ∧
      lckCivilCourtBarred false .ordinaryCivilCourt = false ∧
      lckCivilCourtBarred true .highCourtArt199Writ = false) ∧
    (palCourtBarred true .ordinaryCivilCourt = true ∧
      palCourtBarred false .ordinaryCivilCourt = false ∧
      palCourtBarred true .highCourtArt199Writ = false) ∧
    (jkCourtBarred true .ordinaryCivilCourt = true ∧
      jkCourtBarred false .ordinaryCivilCourt = false ∧
      jkCourtBarred true .highCourtArt199Writ = false) ∧
    (trbCourtBarred true .ordinaryCivilCourt = true ∧
      trbCourtBarred false .ordinaryCriminalCourt = false ∧
      trbCourtBarred true .highCourtArt199Writ = false) ∧
    (wpfCourtBarred true .ordinaryCivilCourt = true ∧
      wpfCourtBarred false .ordinaryCriminalCourt = false ∧
      wpfCourtBarred true .highCourtArt199Writ = false) ∧
    (ncCourtBarred true .ordinaryCivilCourt = true ∧
      ncCourtBarred false .ordinaryCriminalCourt = false ∧
      ncCourtBarred true .highCourtArt199Writ = false) := by
  decide +kernel

end Statutes.CivicTaxationFoodControlAndPublicSafety
