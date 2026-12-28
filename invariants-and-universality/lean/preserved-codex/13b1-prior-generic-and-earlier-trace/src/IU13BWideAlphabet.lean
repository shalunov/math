import IU13BDecodeActual

namespace IU13B1.Wide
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
variable {Z : M.obj}
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

open IU13B1.Guard IU13B1.Decode
variable {ξ ζ : Formula}


def Equivalent (M : ZFCModel.{0}) (π v h w : M.obj) :=
  ∀ i j, M.mem i M.omega → M.mem j M.omega →
    (StemCode.Bit M π v i j ↔ StemCode.Bit M h w i j)

theorem alphabet (p : Grid M h) (π v : M.obj) : ∃ w, real M w ∧ Equivalent M π v h w := by
  obtain ⟨w,c⟩ := M.cut M.omega (push h (push π (push v (M.env M.omega))))
    (fun s => ∃ i j, M.mem i (s 4) ∧ M.mem j (s 4) ∧
      StemCode.Bit M (s 2) (s 3) i j ∧ StemCode.Address M (s 1) i j (s 0))
    (by unfold StemCode.Bit StemCode.Address;int16410)
  change ∀ x, M.mem x w ↔ M.mem x M.omega ∧ ∃ i j, M.mem i M.omega ∧ M.mem j M.omega ∧
    StemCode.Bit M π v i j ∧ StemCode.Address M h i j x at c
  refine ⟨w,(M.laws.power_spec _ _).mpr (fun _ l => ((c _).mp l).1),?_⟩
  intro i j m n
  constructor
  · intro b
    obtain ⟨k,r,z⟩ := p.total m n
    exact ⟨k,(c _).mpr ⟨r,i,j,m,n,b,z⟩,z⟩
  rintro ⟨k,r,z⟩
  obtain ⟨_,_,_,_,_,b,q⟩ := (c _).mp r
  obtain ⟨rfl,rfl⟩ := p.unique q z
  exact b

theorem Equivalent.rev (a : Equivalent M π v h w) : Equivalent M h w π v :=
  fun _ _ l n => (a _ _ l n).symm

theorem Equivalent.scan (a : Equivalent M π v h w) (m : M.mem i M.omega) :
    Scan M π v (Stream M l G) i ↔ Scan M h w (Stream M l G) i :=
  exists_congr fun _ => and_congr_right fun n => a _ _ m n.1

end IU13B1.Wide
