import IU13BSparseTwoWay

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d s t u v n m l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
variable {M : ZFCModel.{0}} {w : Stock V} {w' : Stock M}


theorem push_event (e : Inclusion V M) (top : ∀ z, V.mem z T ↔ CantorOpen V z)
    (σ : Generated V (C V) T B) (h : V.mem U B) :
    ∃ t b W, (∀ z, M.mem z t ↔ CantorOpen M z) ∧ Generated M (C M) t b ∧
      M.mem W b ∧ ∀ x, real V x → (M.mem (e.j x) W ↔ V.mem x U) := by
  obtain ⟨H,⟨t,c,_⟩,a,i,_,k⟩ := (SyntaxTree.characterization top σ _).mp h
  obtain ⟨u,b,r,s⟩ := cantor_events M
  obtain ⟨W,d⟩ := SyntaxTree.total M.omega (C M) (e.j a)
  refine ⟨u,b,W,r,s,SyntaxTree.borel r s (trans_image e t) (lift_count e c) ((e.mem _ _).mpr i) d,?_⟩
  intro x hx
  exact SyntaxTree.absolute e hx (real_image e hx) k (by rw [e.natural]; exact d)

end IU13B1.Sparse
