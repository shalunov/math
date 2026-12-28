import ShuttleIndiscernible
import SharpGroundRealization
import SharpRelativization
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {G : Set V.obj}

/-- The original generic inclusion takes a rank-certified ground
fragment to a certificate against all internal subsets in the extension. -/
theorem sharp_forcing_ground_certificate (M : Presentation O) (g : Generic O G)
    {D R f U : V.obj}
    (points : ∀ i, V.mem i D → ∃ x, V.mem x U ∧ V.atPair f i x)
    (relations : ∀ i x k y, V.mem i D → V.mem x U → V.atPair f i x →
        V.mem k D → V.mem y U → V.atPair f k y → V.atPair R k i → V.mem y x) :
    let j := checkInclusion M g
    (internalMinimalFormula 0 1).holds (extension M g).mem
      (push (j.j D) (fun _ => j.j R)) := by
  intro j
  exact sharp_ground_evaluation_preserved j.j j.members
    (fun a b => j.mem a b) (fun a b => j.ordered a b) points relations

/-- Reselect actual ground indiscernibles in one genuine extension,
then restrict their type to a first-order definable subclass using
the actual evaluation of the same new parameter name. -/
theorem sharp_actual_name_relative_type (M : Presentation O) (g : Generic O G)
    (d φ : Formula) (x y τ : V.obj) (s : Nat → V.obj)
    (t : ∀ p, V.mem p M.carrier →
      typeOver V (nameEnvironment M p x (push τ s)) (nameEnvironment M p y (push τ s))) :
    let E := extension M g
    let j := checkInclusion M g
    let a := push (filterObj M g) (push (j.j x) (g.name ∘ push τ s))
    let b := push (filterObj M g) (push (j.j y) (g.name ∘ push τ s))
    let C := fun i => d.holds E.mem (push i (fun _ => g.name τ))
    sharpClassSat E.mem C a φ ↔ sharpClassSat E.mem C b φ := by
  intro E j a b C
  exact sharp_class_type E.mem d 2 a b rfl
    (name_reselection M g x y (push τ s) t) φ

end IU13B2.Dyadic.InternalTree.Loom
