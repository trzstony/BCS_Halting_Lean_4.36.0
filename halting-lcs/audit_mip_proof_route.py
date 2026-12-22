#!/usr/bin/env python3
"""Check the Halting-LCS MIP* proof uses the manuscript route, not an imported main theorem.

This supplemental audit checks the exact source import closure and specific
lower/upper proof calls.  It does not replace Lean kernel and #print axioms.
"""
from pathlib import Path
from corollary_release_plan import ROOT, plan, digest
import json
import re

TOP = "NativeHaltingLCSMIPComplete"
ALLOWED_PORT = {
    "MIPRE.Tactics",
    "MIPRE.Foundations.ValueApprox.RawInt",
    "MIPRE.Foundations.Games",
    "MIPRE.Foundations.ValueApprox",
    "MIPRE.Foundations.ValueApprox.Cayley",
    "MIPRE.Foundations.ValueApprox.Projective",
    "MIPRE.Foundations.ValueApprox.Gaussian",
    "MIPRE.Foundations.ValueApprox.Norms",
    "MIPRE.Foundations.ValueApprox.Dense",
    "MIPRE.Foundations.ValueApprox.Strategy",
    "MIPRE.Foundations.GameTransport",
    "MIPRE.HaltingGameValue",
    "MIPRE.Foundations.GameDescription",
    "MIPRE.Foundations.ValueApprox.RawStrategy",
    "MIPRE.Foundations.ValueApprox.RawSemantics",
    "MIPRE.Foundations.ValueApprox.RawComplete",
    "MIPRE.Foundations.ValueApprox.RawPrimrec",
    "MIPRE.Foundations.ValueApprox.RE",
    "VidickGameValueBridge",
}
# Verify the mathematical proof route at the source-level joins, not merely
# that all such modules happen to have been imported.
REQUIRED_CALLS = {
    TOP: ["ordinaryMIPStar_subset_RE", "Packed.re_subset_mipStarOneRound",
          "oneRound_to_adaptive_of_score_iff oneRound_value_iff_physical hlo"],
    "NativeCorollaryMIPFixedGap": ["re_halts_fixed_bits", "ExactAlphabet.unamplifiedCompiler_correct",
        "fixed_half_repetition_for_short_games", "concreteMatch", ".repeated k", "R.value_eq",
        "fairGame_perfect_of_operator", "fairGame_gap_of_base_gap"],
    "NativeCorollaryFairRepetition": ["actualAmplification"],
    "NativeOneRoundAdaptiveValue": ["fair_value_implies_physical", "physicalWinAbove_to_oneRound_value"],
    "NativeOrdinaryMIPClass": ["instrumentWinAbove_iff_physical", "mipStar_subset_RE"],
    "NativeAdaptiveInstrumentEquivalence": ["instrumentWinAbove_to_physical", "physical_to_instrumentWinAbove", "physicalWinAbove_re"],
    "NativeFreshRegisterHeterogeneous": ["mixed_strict_witness", "common_dimension", "simulate_accepted_score"],
    "NativeAdaptivePhysicalRE": ["verifierWinAbove_re", "physicalScore_reindex"],
    "NativeAdaptiveRE": ["exists_check_iff"],
    "NativeSequentialRawCertificate": ["pathScore_rational_witness"],
}
def lean_code(data: bytes) -> str:
    """Remove block/line comments and normalize whitespace for call checks."""
    t = data.decode("utf-8")
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    t = re.sub(r"--[^\n]*", "", t)
    return " ".join(t.split())

def main():
    cfg = {"claims": {
        "mip": {"module": TOP, "theorem": "HaltingLCS.NativeAdaptiveTranscript.mipStar_eq_RE"},
        "short": {"module": "NativeCorollaryShortProtocol", "theorem":
                  "HaltingLCS.NativeHaltingLCSSpecification.Packed.cor_mip_short_protocol"},
    }}
    closure = plan(cfg)
    modules = {m["module"]: m for m in closure["modules"]}
    ports = {n for n, m in modules.items() if m["kind"] == "port"}
    if not ports <= ALLOWED_PORT:
        raise SystemExit(f"Unexpected imported Vidick modules: {sorted(ports - ALLOWED_PORT)}")
    for m in closure["modules"]:
        src = (ROOT / m["source"]).read_bytes()
        if digest(src) != m["sha256"]:
            raise SystemExit(f"Source changed during proof-route audit: {m['module']}")
        # Upstream's HaltingGameValue defines this proposition (the statement
        # only); no use of that statement as a result is allowed here.
        if m["module"] != "MIPRE.HaltingGameValue" and re.search(
            r"\bHaltingReducesToGameValue\b", lean_code(src)
        ):
            raise SystemExit(f"Forbidden reference to the upstream main formulation: {m['module']}")
    for mod, calls in REQUIRED_CALLS.items():
        if mod not in modules:
            raise SystemExit(f"Missing proof-route module: {mod}")
        entry = modules[mod]
        text = lean_code((ROOT / entry["source"]).read_bytes())
        missing = [c for c in calls if c not in text]
        if missing:
            raise SystemExit(f"Missing source proof calls in {mod}: {missing}")
        print(f"ROUTE_MODULE {mod} {entry['sha256']} :: {', '.join(calls)}")
    print("ALLOWED_PORT_CLOSURE " + ", ".join(sorted(ports)))
    print(f"PROOF_ROUTE_SOURCE_SHA256 {digest(json.dumps(closure,sort_keys=True).encode())}")
    print("PROOF_ROUTE_SOURCE_AUDIT_PASS")
if __name__ == "__main__":
    main()
