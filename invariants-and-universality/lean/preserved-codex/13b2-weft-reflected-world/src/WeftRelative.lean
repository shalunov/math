import WeftWoodinCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open IU13B1.Large
variable {δ α κ η ρ : V.obj}
open SyntaxAll

theorem countable_woodin (h : ∃ δ, Woodin V δ) :
    ∃ δ, Woodin (Cross.hull V) δ := by
  obtain ⟨φ,d⟩ := has_woodin_form
  let H := Cross.hull V
  let s : Nat → H.obj := fun _ => H.omega
  obtain ⟨δ,w⟩ := h
  have y := (Cross.hullMap V).elementary φ s
  obtain ⟨δ',c⟩ := (d H s).mp (y.mpr ((d V _).mpr ⟨δ,woodin_code.mpr w⟩))
  exact ⟨δ',woodin_code.mp c⟩

theorem woodin_consistency
    (h : IU16410.Consistent (fun V => ∃ δ, Woodin V δ)) :
    IU16410.Consistent (fun E => ∃ δ, Woodin E δ ∧ E.mem E.omegaTwo δ ∧
      AssertionI E ∧ DyadicAgreement E) := by
  obtain ⟨V,v⟩ := h
  obtain ⟨δ,w⟩ := countable_woodin v
  have : Countable (Cross.hull V).obj := Cross.small_hull V
  exact woodin_agreement w

theorem prepared_woodin (h : ∃ δ, Woodin V δ) :
    ∃ δ, Woodin (Cross.hull V) δ ∧ WithWoodin (Cross.hull V) δ := by
  obtain ⟨δ,w⟩ := countable_woodin h
  have : Countable (Cross.hull V).obj := Cross.small_hull V
  exact ⟨δ,w,woodin_run w⟩

end IU13B2.Dyadic.InternalTree.Loom
