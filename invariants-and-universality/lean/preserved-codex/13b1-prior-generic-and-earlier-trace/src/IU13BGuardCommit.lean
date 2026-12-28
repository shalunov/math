import IU13BGuardCompile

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
variable {u' t₀ f' U' T' E' C' K' Q' a' b₀' l' : M.obj} {G' : Set M.obj}

theorem commit (L : Presentation P)
    (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (res : TraceName.Resolved L A l π τ d r v X Y p q t K b)
    {S : Set M.obj} (pass₀ : Pass M π d r X Y S) (hp : p ∈ Lift M l S)
    (g : Generic P G) (inc : Lift M l S ⊆ G) :
    p ∈ G ∧ g.mem (g.name t) (g.name K) ∧ g.name b = g.name τ := by
  obtain ⟨_,_,st,_⟩ := trace_eq L s pass₀ g inc
  obtain ⟨m,hm,e,scan⟩ := res.2.2
  obtain ⟨u,k,_⟩ := scan g
  have tr : g.mem (g.name t) (g.name K) := by
    apply (k _).mpr
    refine ⟨((extension L g).laws.power_spec _ _).mpr ?_,(u.member _).mpr
      ⟨hm,e.symm ▸ inc hp⟩,u.pass.mpr (st.symm ▸ pass₀)⟩
    intro j hj
    obtain ⟨i,w,rfl⟩ := (u.2 j).mp hj
    exact (Reading.digit (checkInclusion L g) _).mpr ⟨_,w.1,rfl⟩
  exact ⟨inc hp,tr,((res.2.1.2 G g).2 tr).2⟩

def Covers (L : Presentation P) (A l p b t K τ C' E' T' u' K' f' U' a' t₀ x y π v X Y d r : M.obj)
    (yes : Bool) :=
  ∃ A' l', M.Map l' M.omega A' ∧ Traced M T' C' E' a' u' K' π v X Y d r l' ∧
    (∀ (N : ZFCModel.{0}) (ι : Inclusion M N) I Z, Induced M T' C' E' Z → Visible ι I Z →
      t₀ ∈ Z → let S := Stream M l' Z
      Pass M π d r X Y S ∧ Stream M l (Lift M l S) = S ∧
        LocalFilter M L.carrier L.edges A (Lift M l S) ∧ p ∈ Lift M l S) ∧
    ∀ {G}, ∀ g : Generic P G, ∀ I Z, Induced M T' C' E' Z →
      Visible (checkInclusion L g) I Z → t₀ ∈ Z →
      let N := extension L g
      let j := checkInclusion L g
      let rd := fun k => interpret N I (j.j k)
      let S := Stream M l' Z
      (Appears M l S G ↔ rd u' = g.name t) ∧
      (Appears M l S G → Reading.Trace M A G = Lift M l S ∧
       Hits M L.carrier L.edges A G ∧ Stream M l G = S ∧ p ∈ G ∧
       N.mem (g.name t) (g.name K) ∧ rd a' = g.name b ∧ rd a' = g.name τ ∧
       N.mem (g.name t) (rd K') ∧ N.atPair (rd f') (j.j x) (j.j y) ∧
       sign yes (N.atPair (rd U') (g.name b) (j.j x)))

end IU13B1.Guard
