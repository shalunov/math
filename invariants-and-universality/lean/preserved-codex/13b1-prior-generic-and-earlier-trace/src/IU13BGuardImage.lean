import IU13BGuardMix

namespace IU13B1.Guard
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU13B1.Sparse IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
open IU11121.Forcing.Syntax
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 4000000
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ l g o z₀ : M.obj}
open IU13B1.Motion IU13B1.Supports IU13B1.TraceName
variable {L : Presentation P} {a₀ e₀ p₀ z₁ u₀ v₀ x₀ b₀ : M.obj} {yes : Bool} {θ : Formula}
open IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree
variable {b' t' : N.obj}
variable {Q c₀ S₀ L₀ D₀ Q₀ H₀ F₀ P₀ K₀ A₀ : M.obj} {φ ψ : Formula}
variable {l₀ : List Formula} {params : List M.obj}
open InternalTree.SyntaxAll IU13B1.Tail
variable {J P₁ L₁ T₁ D₁ : M.obj}
open IU13B1.Digit IU13B2.Dyadic.InternalTree.Construction
variable {u₁ u₂ u₃ u₄ u₅ u₆ w₁ w₂ w₃ π₁ v₁ v₂ v₃ a₁ d₁ d₂ e₁ e₂ j₁ j₂ b₁ b₂ : M.obj}

theorem mix (hx : real M x) (hy : real M y) : ∃ w, real M w ∧ Mix M M.omega w x y := by
  let z := M.empty
  let a := M.succ z
  have hn := M.laws.infinity.1.1
  have ha := M.laws.infinity.1.2 _ hn
  obtain ⟨R,p⟩ := M.relate M.omega M.omega (push z (push a (push x (M.env y))))
    (fun s => (s 0 = s 2 ∧ M.mem (s 1) (s 4)) ∨ (s 0 = s 3 ∧ M.mem (s 1) (s 5)))
    (by int16410)
  change M.Rel _ _ R (fun n i => (n = z ∧ M.mem i x) ∨ (n = a ∧ M.mem i y)) at p
  obtain ⟨w,h,c⟩ := word M R
  refine ⟨w,h,z,a,R,rfl,rfl,c,⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    have n := (M.laws.power_spec _ _).mp hx i hi
    exact ⟨n,(p.2 _ _ hn n).mpr (.inl ⟨rfl,hi⟩)⟩
  · intro i hi e
    exact (((p.2 _ _ hn hi).mp e).resolve_right (fun j => M.succ_ne _ j.1.symm)).2
  · intro i hi
    have n := (M.laws.power_spec _ _).mp hy i hi
    exact ⟨n,(p.2 _ _ ha n).mpr (.inr ⟨rfl,hi⟩)⟩
  intro i hi e
  exact (((p.2 _ _ ha hi).mp e).resolve_left (fun j => M.succ_ne _ j.1)).2

def Image (M : ZFCModel.{0}) (o w w₁ X Y d r : M.obj) :=
  ∃ u₁ u₂ u₃ u₄ u₅, Mix M o w w₁ u₁ ∧ Mix M o u₁ X u₂ ∧ Mix M o u₂ d u₃ ∧
    Mix M o u₃ u₄ u₅ ∧ Chart M u₄ Y ∧ Chart M u₅ r

theorem upImage (M : ZFCModel.{0}) (o w w₁ X Y d r : Nat) :
    Up M (fun s => Image M (s o) (s w) (s w₁) (s X) (s Y) (s d) (s r)) := by
  unfold Image
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  apply Up.some
  exact (upMix M (o+5) (w+5) (w₁+5) 4).both ((upMix M (o+5) 4 (X+5) 3).both
    ((upMix M (o+5) 3 (d+5) 2).both ((upMix M (o+5) 2 1 0).both
      ((upChart M 1 (Y+5)).both (upChart M 0 (r+5))))))

end IU13B1.Guard
