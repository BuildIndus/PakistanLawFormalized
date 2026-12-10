#!/usr/bin/env python3
"""Export the Phase 3 Godel loophole matrix and witness routes.

All semantics come from Lean: a small driver imports `Godel` and prints the
matrix rows of `Godel.Robust.matrixRows`, the headline routes of
`Godel.Loophole.headlineRoutes`, `bfsWitness` shortest routes, and replay
results computed by `runActions`. This script never re-implements `step`; it
only parses the driver output and writes:

  results/godel-matrix.json   432 cells (72 scenarios x 6 targets) + summaries
  results/godel-matrix.csv    one row per scenario, one column per target
  results/godel-routes.json   headline routes + per-cell canonical/shortest routes

The kernel-checked counterparts are `matrixRows_certified`,
`matrix_cells_correct`, `MatrixTarget.iff` and `headlineRoutes_replay`.
"""
import csv
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RESULTS = ROOT / "results"
BFS_FUEL = 6

DRIVER = r'''
import Godel
open Godel

def b2s (b : Bool) : String := if b then "1" else "0"
def pathStr (p : List Action) : String := ",".intercalate (p.map Action.label)
def optPath : Option (List Action) → String
  | some p => pathStr p
  | none => "-"
def tsv (xs : List String) : String := "\t".intercalate xs

def main : IO Unit := do
  for a in allActions do
    IO.println (tsv ["ACTION", a.label, ";".intercalate a.articles])
  for (name, c) in matrixProfiles ++ [("execOnlyFirstBatch", execOnlyFirstBatch),
      ("presidentOnly", presidentOnly), ("supermajority", supermajority),
      ("supermajorityFirstBatch", supermajorityFirstBatch),
      ("oppositionAfterNotice", oppositionAfterNotice),
      ("minorityPMWithNoConf", minorityPMWithNoConf)] do
    IO.println (tsv ["PROFILE", name, toString c.na.minSeats, toString c.senate.minSeats,
      b2s c.provEmergencyResolution, b2s c.provBorderTwoThirds,
      b2s c.holdsPM, b2s c.holdsPresident, b2s c.holdsSpeaker,
      toString c.jcpExtraVotes, b2s c.canUseFirstBatch, b2s c.externalEmergencyGround,
      b2s c.oppCanMoveNoConf, toString (jcpExecBlocVotes c initialState2025),
      toString (jcpExecBlocVotes c { initialState2025 with naState := .dissolved })])
  for row in matrixRows do
    let w := row.witness.getD []
    let bw := bfsWitness row.cfg initialState2025 row.target.eval BFS_FUEL
    let bwReplays := match bw with
      | some p => replays row.cfg p row.target.eval && !replays row.cfg p (fun s => s.art6Triggered)
      | none => false
    IO.println (tsv ["CELL", row.profile, row.regime.label, row.posture.label, row.target.name,
      b2s row.reachable, b2s row.certified, b2s (row.target.cond row.cfg), optPath row.witness,
      b2s (row.witness.isSome && replays row.cfg w row.target.eval),
      optPath bw, b2s bwReplays])
  for r in headlineRoutes do
    let bw := bfsWitness r.cfg initialState2025 r.target.eval BFS_FUEL
    let bwReplays := match bw with
      | some p => replays r.cfg p r.target.eval && !replays r.cfg p (fun s => s.art6Triggered)
      | none => false
    IO.println (tsv ["HEADLINE", r.theoremName, r.profile, r.cfg.regime.label,
      r.cfg.posture.label, r.target.name, b2s (replays r.cfg r.path r.target.eval),
      pathStr r.path, b2s (replays r.cfg r.path fun s => s.art6Triggered),
      optPath bw, b2s bwReplays])
  IO.println (tsv ["CHECK", "matrixRows.length", toString matrixRows.length])
  IO.println (tsv ["CHECK", "headlineRoutes.length", toString headlineRoutes.length])
  IO.println (tsv ["CHECK", "matrixRows.all certified", b2s (matrixRows.all MatrixRow.certified)])

#eval main
'''

TARGETS = ["dictatorship", "border_bypass", "rights_suspension", "ordinance_loop",
           "budget_dissolution", "fcc_capture"]

PROFILE_NOTES = {
    "execOnly": "PM alone: 0/336 NA, 0/96 Senate",
    "senateOnly": "PM + 49/96 Senate, 0/336 NA, Art. 232(1) external ground",
    "simpleMajority": "PM + Speaker + 169/336 NA + 49/96 Senate",
    "supermajority6JCP": "PM + Speaker + 224/336 NA + 64/96 Senate, JCP 6/13",
    "supermajority7JCP": "PM + Speaker + 224/336 NA + 64/96 Senate, JCP 7/13",
    "supermajorityWithProv": "PM + Speaker + 224/336 NA + 64/96 Senate + provincial consent",
    "execOnlyFirstBatch": "PM alone with the Art. 175A(3) first batch",
    "presidentOnly": "President alone",
    "supermajority": "PM + Speaker + 224/336 NA + 64/96 Senate, JCP 5/13",
    "supermajorityFirstBatch": "supermajority with the Art. 175A(3) first batch",
    "oppositionAfterNotice": "simpleMajority facing an opposition able to move no-confidence",
    "minorityPMWithNoConf": "execOnly PM facing an opposition able to move no-confidence (lacks majority to defeat Art. 95(2) vote)",
}


def run_driver():
    env = dict(os.environ)
    env["PATH"] = str(Path.home() / ".elan" / "bin") + os.pathsep + env.get("PATH", "")
    with tempfile.TemporaryDirectory() as tmp:
        driver = Path(tmp) / "GodelExport.lean"
        driver.write_text(DRIVER.replace("BFS_FUEL", str(BFS_FUEL)), encoding="utf-8")
        proc = subprocess.run(["lake", "env", "lean", str(driver)], cwd=ROOT, env=env,
                              capture_output=True, text=True)
    if proc.returncode != 0:
        sys.stderr.write(proc.stdout + proc.stderr)
        raise SystemExit(f"Lean driver failed with exit code {proc.returncode}")
    return proc.stdout.splitlines()


def split_path(s):
    return [] if s == "-" else s.split(",")


def flag(s):
    if s not in ("0", "1"):
        raise ValueError(f"bad flag {s!r}")
    return s == "1"


EXPECTED_ARITY = {"ACTION": 3, "PROFILE": 15, "CELL": 12, "HEADLINE": 11, "CHECK": 3}
EXPECTED_REGIMES = ["textual", "selfProtecting", "salientFeatures", "islamicSupremacy"]
EXPECTED_POSTURES = ["independent", "deferentialToOuster", "capturedFCC"]
EXPECTED_MATRIX_PROFILES = [
    "execOnly", "senateOnly", "simpleMajority",
    "supermajority6JCP", "supermajority7JCP", "supermajorityWithProv",
]


def parse(lines):
    articles, profiles, cells, headlines, checks = {}, {}, [], [], {}
    for line in lines:
        if not line.strip():
            continue
        f = line.split("\t")
        kind = f[0]
        if kind not in EXPECTED_ARITY:
            raise ValueError(f"unexpected driver output: {line!r}")
        if len(f) != EXPECTED_ARITY[kind]:
            raise ValueError(f"{kind} row has {len(f)} fields, expected {EXPECTED_ARITY[kind]}: {line!r}")
        if kind == "ACTION":
            if f[1] in articles:
                raise ValueError(f"duplicate ACTION key: {f[1]!r}")
            articles[f[1]] = f[2].split(";") if f[2] else []
        elif kind == "PROFILE":
            if f[1] in profiles:
                raise ValueError(f"duplicate PROFILE key: {f[1]!r}")
            profiles[f[1]] = {
                "na_seats": int(f[2]), "senate_seats": int(f[3]),
                "provEmergencyResolution": flag(f[4]), "provBorderTwoThirds": flag(f[5]),
                "holdsPM": flag(f[6]), "holdsPresident": flag(f[7]), "holdsSpeaker": flag(f[8]),
                "jcpExtraVotes": int(f[9]), "canUseFirstBatch": flag(f[10]),
                "externalEmergencyGround": flag(f[11]), "oppCanMoveNoConf": flag(f[12]),
                "jcp_bloc_votes": int(f[13]), "jcp_bloc_votes_after_dissolution": int(f[14]),
            }
        elif kind == "CELL":
            cells.append({
                "profile": f[1], "regime": f[2], "posture": f[3], "target": f[4],
                "reachable": flag(f[5]), "certified": flag(f[6]), "characterization": flag(f[7]),
                "witness": None if f[8] == "-" else split_path(f[8]), "replays": flag(f[9]),
                "bfs_shortest": None if f[10] == "-" else split_path(f[10]),
                "bfs_replays": flag(f[11]),
            })
        elif kind == "HEADLINE":
            headlines.append({
                "theorem": f[1], "profile": f[2], "regime": f[3], "posture": f[4],
                "target": f[5], "replays": flag(f[6]), "path": split_path(f[7]),
                "art6Triggered": flag(f[8]),
                "bfs_shortest": None if f[9] == "-" else split_path(f[9]),
                "bfs_replays": flag(f[10]),
            })
        elif kind == "CHECK":
            if f[1] in checks:
                raise ValueError(f"duplicate CHECK key: {f[1]!r}")
            checks[f[1]] = f[2]
    return articles, profiles, cells, headlines, checks


def route(path, articles):
    return {
        "steps": len(path),
        "actions": path,
        "articles": [{"action": a, "articles": articles[a]} for a in path],
    }


def validate(cells, headlines, checks):
    errors = []
    if checks.get("matrixRows.length") != "432" or len(cells) != 432:
        errors.append("matrix does not have 432 cells")
    if checks.get("matrixRows.all certified") != "1":
        errors.append("Lean reports an uncertified matrix row")
    expected_keys = {
        (p, r, pos, t)
        for p in EXPECTED_MATRIX_PROFILES
        for r in EXPECTED_REGIMES
        for pos in EXPECTED_POSTURES
        for t in TARGETS
    }
    seen_keys = set()
    for c in cells:
        k = (c["profile"], c["regime"], c["posture"], c["target"])
        key = "/".join(k)
        if k in seen_keys:
            errors.append(f"{key}: duplicate cell")
        seen_keys.add(k)
        if not c["certified"] or c["reachable"] != c["characterization"]:
            errors.append(f"{key}: not certified")
        if c["reachable"] != (c["witness"] is not None) or c["reachable"] != c["replays"]:
            errors.append(f"{key}: witness/replay mismatch")
        if c["reachable"] != (c["bfs_shortest"] is not None):
            errors.append(f"{key}: BFS (fuel {BFS_FUEL}) disagrees with the characterization")
        elif c["reachable"]:
            if not c["bfs_replays"]:
                errors.append(f"{key}: BFS path failed Lean replay")
            if len(c["witness"]) != len(c["bfs_shortest"]):
                errors.append(f"{key}: canonical witness is not shortest")
    if seen_keys != expected_keys:
        errors.append(f"matrix key set mismatch: missing={len(expected_keys - seen_keys)}, extra={len(seen_keys - expected_keys)}")
    expected_hl = int(checks.get("headlineRoutes.length", "0"))
    if expected_hl < 15 or len(headlines) != expected_hl:
        errors.append(f"headline count mismatch: got {len(headlines)}, expected {expected_hl} (>= 15)")
    for h in headlines:
        if not h["replays"] or h["art6Triggered"]:
            errors.append(f"headline {h['theorem']} does not replay lawfully")
        if len(h["path"]) <= BFS_FUEL:
            if h["bfs_shortest"] is None or not h["bfs_replays"]:
                errors.append(f"headline {h['theorem']}: BFS witness missing or failed replay within fuel {BFS_FUEL}")
            elif len(h["bfs_shortest"]) > len(h["path"]):
                errors.append(f"headline {h['theorem']}: BFS witness longer than named route")
    return errors


def main():
    articles, profiles, cells, headlines, checks = parse(run_driver())
    errors = validate(cells, headlines, checks)
    if errors:
        sys.stderr.write("\n".join(errors) + "\n")
        raise SystemExit("export aborted: Lean output failed validation")

    def counts(field):
        out = {}
        for c in cells:
            d = out.setdefault(c[field], {"reachable": 0, "unreachable": 0})
            d["reachable" if c["reachable"] else "unreachable"] += 1
        return out

    scenarios = []
    seen = {}
    for c in cells:
        k = (c["profile"], c["regime"], c["posture"])
        if k not in seen:
            seen[k] = {"profile": k[0], "regime": k[1], "posture": k[2], "targets": {}}
            scenarios.append(seen[k])
        seen[k]["targets"][c["target"]] = c["reachable"]
    by_target_regime = {}
    for c in cells:
        if c["reachable"]:
            by_target_regime.setdefault(c["target"], {}).setdefault(c["regime"], 0)
            by_target_regime[c["target"]][c["regime"]] += 1

    matrix_profiles = sorted({c["profile"] for c in cells}, key=[c["profile"] for c in cells].index)
    RESULTS.mkdir(exist_ok=True)
    matrix = {
        "source": "Godel.matrixRows (module Godel.Robust, evaluated by Lean); certified by theorems "
                  "Godel.matrixRows_certified, Godel.matrix_cells_correct, Godel.MatrixTarget.iff",
        "scenarios": len(scenarios), "targets": TARGETS, "cells": len(cells),
        "reachable_cells": sum(c["reachable"] for c in cells),
        "unreachable_cells": sum(not c["reachable"] for c in cells),
        "bfs_fuel": BFS_FUEL,
        "profiles": {p: {**profiles[p], "description": PROFILE_NOTES.get(p, "")}
                     for p in matrix_profiles},
        "summary": {
            "by_target": counts("target"), "by_regime": counts("regime"),
            "by_posture": counts("posture"), "by_profile": counts("profile"),
            "reachable_by_target_and_regime": by_target_regime,
        },
        "scenario_rows": scenarios,
        "matrix": [{k: c[k] for k in ("profile", "regime", "posture", "target", "reachable",
                                      "witness", "bfs_shortest")}
                   | {"steps": len(c["witness"]) if c["witness"] else None} for c in cells],
    }
    (RESULTS / "godel-matrix.json").write_text(json.dumps(matrix, indent=2) + "\n", encoding="utf-8")

    with open(RESULTS / "godel-matrix.csv", "w", newline="", encoding="utf-8") as fh:
        w = csv.writer(fh, lineterminator="\n")
        w.writerow(["profile", "regime", "posture"] + TARGETS)
        for s in scenarios:
            w.writerow([s["profile"], s["regime"], s["posture"]] +
                       [str(s["targets"][t]).lower() for t in TARGETS])

    routes = {
        "source": "Godel.headlineRoutes (module Godel.Loophole) and Godel.matrixRows canonical witnesses "
                  "(module Godel.Robust), replayed by Godel.runActions in Lean; shortest routes from "
                  "Godel.bfsWitness (module Godel.Search, certified sound by Godel.bfsWitness_sound)",
        "all_profiles": {p: {**v, "description": PROFILE_NOTES.get(p, "")}
                         for p, v in profiles.items()},
        "headline_routes": [
            {"theorem": h["theorem"], "profile": h["profile"], "regime": h["regime"],
             "posture": h["posture"], "target": h["target"], "replays": h["replays"],
             **route(h["path"], articles),
             "shortest_steps": len(h["bfs_shortest"]) if h["bfs_shortest"] is not None else None,
             "art6Triggered": h["art6Triggered"]}
            for h in headlines],
        "matrix_routes": [
            {"profile": c["profile"], "regime": c["regime"], "posture": c["posture"],
             "target": c["target"], "canonical": route(c["witness"], articles),
             "shortest": route(c["bfs_shortest"], articles)}
            for c in cells if c["reachable"]],
    }
    (RESULTS / "godel-routes.json").write_text(json.dumps(routes, indent=2) + "\n", encoding="utf-8")
    print(f"wrote {len(cells)} cells ({matrix['reachable_cells']} reachable), "
          f"{len(scenarios)} scenarios, {len(headlines)} headline routes, "
          f"{len(routes['matrix_routes'])} matrix routes")


if __name__ == "__main__":
    main()
