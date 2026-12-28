import IU13BWideProgram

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


def SlotsAgree (M : ZFCModel.{0}) (l l' : M.obj) (G Z : Set M.obj) :=
  ∀ i, M.mem i M.omega → (M.app l i ∈ G ↔ M.app l' i ∈ Z)

theorem Display.same (a : Display L l h d r X Y v n t K b)
    (z : Traced M T' C' E' a' u' K' h v X Y d r l')
    (de : Decoded M yes θ w x y T' C' E' u' K' f' U' a' t₀)
    (g : Generic P G) (ig : Induced M T' C' E' G') {I : (extension L g).obj}
    (vis : Visible (checkInclusion L g) I G') (m : t₀ ∈ G') (nm : n ∈ Stream M l' G') :
    let N := extension L g
    let j := checkInclusion L g
    let rd := fun k => interpret N I (j.j k)
    (SlotsAgree M l l' G G' ↔ rd u' = g.name t) ∧
    (SlotsAgree M l l' G G' → g.mem (g.name t) (g.name K) ∧ rd a' = g.name b) := by
  intro N j rd
  obtain ⟨_,_,_,_,_,k⟩ := a
  obtain ⟨f,e,ke⟩ := k g
  obtain ⟨u,b₀⟩ := z.1 _ _ _ _ ig vis ⟨_,m⟩
  have st (p : SlotsAgree M l l' G G') : Stream M l G = Stream M l' G' := by
    ext i
    exact and_congr_right (p i)
  constructor
  · constructor
    · intro p
      rw [st p] at f
      exact N.laws.ext _ _ fun i => (u.2 i).trans (f.2 i).symm
    intro p i hi
    have e : i ∈ Stream M l G ↔ i ∈ Stream M l' G' :=
      (f.member i).symm.trans ((iff_of_eq (congrArg (fun a : N.obj => N.mem (j.j i) a)
        p.symm)).trans (u.member i))
    exact ⟨fun h => (e.mp ⟨hi,h⟩).2,fun h => (e.mpr ⟨hi,h⟩).2⟩
  intro p
  have pass₀ := z.2 _ _ _ _ ig vis ⟨_,m⟩ (de.value ig vis m).1
  refine ⟨ke.mpr (by rw [st p];exact ⟨nm,pass₀⟩),?_⟩
  apply N.laws.ext
  intro i
  by_cases hi : N.mem i N.omega
  · obtain ⟨k,hk,rfl⟩ := (Reading.digit j _).mp hi
    exact (b₀.2 k hk).trans (by rw [←st p];exact (e.2 k hk).symm)
  exact iff_of_false (fun h => hi ((N.laws.power_spec _ _).mp b₀.1 _ h))
    (fun h => hi ((N.laws.power_spec _ _).mp e.1 _ h))

end IU13B1.Wide
