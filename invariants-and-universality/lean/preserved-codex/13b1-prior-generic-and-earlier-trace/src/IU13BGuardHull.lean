import IU13BGuardOriginal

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
variable {Z : M.obj}

def Lift (M : ZFCModel.{0}) (l : M.obj) (I : Set M.obj) : Set M.obj :=
  {p | ∃ i ∈ I, M.app l i = p}

theorem hull {I : Set M.obj} (L : Presentation P)
    (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (y : Pass M π d r X Y I) :
    Stream M l (Lift M l I) = I ∧
      LocalFilter M L.carrier L.edges A (Lift M l I) := by
  have sub : ∀ p ∈ Lift M l I, M.mem p A := by
    rintro _ ⟨i,h,rfl⟩
    exact (s.read.domain.2 _ (y.1 _ h).1).1
  have eq : Stream M l (Lift M l I) = I := by
    ext i
    constructor
    · rintro ⟨hi,j,m,k⟩
      obtain ⟨hj,x⟩ := y.1 _ m
      have hp := (s.masks.carrier _ hj).mp x
      apply y.2.2.1 j m i hi
      · exact (s.masks.carrier _ hi).mpr (k ▸ hp)
      apply (s.masks.edge _ _ hj hi).mpr
      rw [← k]
      exact (Certificate.ordered L).1 _ hp
    exact fun u => ⟨(y.1 _ u).1,_,u,rfl⟩
  exact ⟨eq,(pass_iff s.read s.masks sub).mp (eq.symm ▸ y)⟩

theorem trace_eq {I : Set M.obj} (L : Presentation P)
    (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (y : Pass M π d r X Y I) (g : Generic P G) (c : Lift M l I ⊆ G) :
    Reading.Trace M A G = Lift M l I ∧ Hits M L.carrier L.edges A G ∧
      Stream M l G = I ∧ ∀ i, M.mem i M.omega →
        (g.mem (check L g i) (g.name τ) ↔ Scan M π v I i) := by
  obtain ⟨e,h⟩ := hull L s y
  obtain ⟨j,r',z⟩ := Hulls.identify s g h (fun _ k =>
    (Hulls.contact L g (h.inside _ k).2).mp (c k))
  rw [e] at z
  rw [← j,stream_sub s.read.domain] at e
  exact ⟨j,r',e,z⟩

end IU13B1.Guard
