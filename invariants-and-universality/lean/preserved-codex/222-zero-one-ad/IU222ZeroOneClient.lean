import IU222ZeroOne

open Lean IU16410 IU823FO IU222FO
set_option autoImplicit false
set_option pp.universes true
universe u

#check (IU222FO.zero_one_of_ad : ∀ M : Model.{u}, AD M →
  ∀ {I}, CountableIn M I → ∀ P, D (base M) P →
    (∀ r t, Rows M I r → Rows M I t → FlipPair M I r t → (P r ↔ P t)) →
    Typical M I P ∨ Null M I P)
#check (IU222FO.fair_facts_of_ad : ∀ M : Model.{u}, AD M → FairFacts M)

set_option pp.universes false
section
variable (M : Model.{u}) (ad : AD M)
#check (fair_facts_of_ad M ad).sections
#check @FairFacts.full M (fair_facts_of_ad M ad)
#check @FairFacts.simultaneous M (fair_facts_of_ad M ad)
#check @FairFacts.zero_one M (fair_facts_of_ad M ad)

example : ∀ I J U, CountableIn M I → M.sub J I → IU222FO.Complement M I J U →
    ∀ E, Typical M I (fun r => M.mem r E) ↔
      Typical M J (fun r => Typical M U (fun t => M.mem (splice M I J r t) E)) :=
  (fair_facts_of_ad M ad).sections

example : ∀ {I}, CountableIn M I → Positive M I (fun _ => True) :=
  (fair_facts_of_ad M ad).full

example : ∀ {I J}, CountableIn M I → CountableIn M J →
    ∀ P : M.obj → M.obj → Prop, D (base M).up (fun t => P t.1 t.2) →
      (∀ j, M.mem j J → Typical M I (P j)) →
        Typical M I (fun r => ∀ j, M.mem j J → P j r) :=
  (fair_facts_of_ad M ad).simultaneous

example : ∀ {I}, CountableIn M I → ∀ P, D (base M) P →
    (∀ r t, Rows M I r → Rows M I t →
      (∀ i, M.mem i I → TailEq (IU222FO.row M r i) (IU222FO.row M t i)) →
        (P r ↔ P t)) → Typical M I P ∨ Null M I P :=
  (fair_facts_of_ad M ad).zero_one
end

#print axioms IU222FO.zero_one_of_ad
#print axioms IU222FO.fair_facts_of_ad
#print axioms IU222FO.Dyadic.splice_prefix_flip

run_cmd do
  let env ← getEnv
  for n in #[`IU222FO.zero_one_of_ad, `IU222FO.fair_facts_of_ad] do
    let some i := env.getModuleIdxFor? n | throwError "missing {n}"
    unless env.header.moduleNames[i.toNat]! == `IU222ZeroOne do throwError "wrong origin for {n}"
  let some i := env.header.moduleNames.findIdx? (· == `IU222ZeroOne) | throwError "module missing"
  let cs := env.header.moduleData[i]!.constants
  for c in cs do
    let axs ← collectAxioms c.name
    for ax in axs do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {c.name}"
    IO.println s!"AXIOMS {c.name} {axs}"
  IO.println s!"IU222ZeroOne {cs.size} declarations standard only"
