import QMC.DiamondWires.SingleWireCoupling
import QMC.DiamondWires.DWBridgeOfPair

/-!
# Unconditional Analytical Bridge for the Degree-3 Diamond-Wires Reduction (`NetworkAdditivity.lean`)

Combines:
- `TransferParity.canonicalBaseTraceHyp` (`OpenChainCert` + `OpenChainGap`),
- `SingleWireCoupling.exists_sec6Params_and_signed_pairCouplingHyp` (Sections 5.1–5.4 + 6.1–6.2),
- `DWBridgeOfPair.dwAnalyticalBridge_of_signedPair` (Sections 6.3–6.5 + Section 3 `PathEncoding` + bit-precision bounds),

to produce the unconditional `dwAnalyticalBridge : DWPipeline.DWAnalyticalBridge` with
ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, and ZERO custom axioms.
-/

namespace QMC.DiamondWires.NetworkAdditivity

/-- Unconditional `DWPipeline.DWAnalyticalBridge` discharging every analytical, spectral,
    perturbation-hierarchy, Möbius-truncation, and rounding hypothesis of `DWPipeline.dwReduceFn`. -/
noncomputable def dwAnalyticalBridge : DWPipeline.DWAnalyticalBridge :=
  let h := SingleWireCoupling.exists_sec6Params_and_signed_pairCouplingHyp
    TransferParity.canonicalBaseTraceHyp
  let P := Classical.choose h
  let hH := Classical.choose_spec h
  let H := Classical.choose hH
  let hsign := Classical.choose_spec hH
  DWBridgeOfPair.dwAnalyticalBridge_of_signedPair
    TransferParity.canonicalBaseTraceHyp P { toPairCouplingHyp := H, hsign := hsign }

end QMC.DiamondWires.NetworkAdditivity
