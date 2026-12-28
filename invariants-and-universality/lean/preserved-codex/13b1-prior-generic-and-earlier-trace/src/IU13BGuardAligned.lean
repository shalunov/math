import IU13BGuardRealized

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

theorem match_filter (L : Presentation P) (s : Setup L H A U f a l π τ d r v X Y Z l₀)
    (res : TraceName.Resolved L A l π τ d r v X Y p q t K b)
    (z : Traced M T' C' E' a' u' K' π v X Y d r l')
    (de : Decoded M yes ψ w x y T' C' E' u' K' f' U' a' t₀)
    (g : Generic P G) (ig : Induced M T' C' E' G') {F' : (extension L g).obj}
    (vis : Visible (checkInclusion L g) F' G') (ht : t₀ ∈ G')
    (sub : Lift M l (Stream M l' G') ⊆ G) :
    let N := extension L g
    let j := checkInclusion L g
    let rd := fun k => interpret N F' (j.j k)
    Reading.Trace M A G = Lift M l (Stream M l' G') ∧ Hits M L.carrier L.edges A G ∧
      Stream M l G = Stream M l' G' ∧ rd u' = g.name t ∧ rd a' = g.name b ∧
      N.mem (g.name t) (rd K') ∧ N.atPair (rd f') (j.j x) (j.j y) ∧
      sign yes (N.atPair (rd U') (g.name b) (j.j x)) ∧
      (N.mem (g.name t) (g.name K) → rd a' = g.name τ) := by
  intro N j rd
  obtain ⟨pa,_,_,tr,_,c,ev⟩ := z.lift L s de ig vis ht
  obtain ⟨eq,hh,st,_⟩ := trace_eq L s pa g sub
  obtain ⟨_,_,_,scan⟩ := res.2.2
  have u := (scan g).1
  rw [st] at u
  have te : rd u' = g.name t := N.laws.ext _ _ fun i => (tr.2 i).trans (u.2 i).symm
  have sc := computes (N := N) (ι := j) (b' := g.name b) (t' := g.name t)
    (d := l) (π := π) (v := v) (scan g).1 (scan g).2.2
  rw [← te] at sc
  have be : rd a' = g.name b := c.unique sc
  refine ⟨eq,hh,st,te,be,?_,ev.2.1,?_,fun k => be.trans ((res.2.1.2 G g).2 k).2⟩
  · rw [←te]
    exact ev.1
  rw [←be]
  exact ev.2.2

end IU13B1.Guard
