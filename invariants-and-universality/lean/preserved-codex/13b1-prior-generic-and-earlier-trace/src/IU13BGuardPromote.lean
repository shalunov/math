import IU13BGuardGate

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

theorem permit [Countable M.obj] (L : Presentation P) (m : M.Map l M.omega A)
    (by₀ : Binary M π v Y) (br : Binary M π u r) (hd : real M d)
    (all : ∀ {G}, ∀ g : Generic P G, g.mem (g.name t) (g.name K) →
      Pass M π d u X v (Stream M l G)) :
    Permit M M.omega L.carrier L.edges (M.power L.carrier) l X Y d r t K := by
  intro p _
  apply demand (ordered L)
  · obtain ⟨φ,g,_⟩ := (upOpposes M 1 2 0 3 4).either (upGate M 5 1 2 6 7 8 9 10 0)
    let s := push L.edges (push (M.power L.carrier) (push t (push K (push M.omega
      (push l (push X (push Y (push d (M.env r)))))))))
    exact ⟨φ,s,fun q => (g (push q s)).symm⟩
  intro q eq
  have lq := (L.edge _ _).mp eq
  obtain ⟨G,g,h⟩ := generate P lq.1
  by_cases j : g.mem (g.name t) (g.name K)
  · obtain ⟨a,ha,m₀⟩ := (holds_mem L g t K).mp j
    obtain ⟨c,_,i,k⟩ := g.directed _ h _ ha
    refine ⟨c,(L.edge _ _).mpr i,.inr (gate L m by₀ br hd ?_)⟩
    intro Z z hc
    exact all z ((holds_mem L z t K).mpr ⟨a,z.weaker _ hc _ k,m₀⟩)
  obtain ⟨a,ha,m₀⟩ := (holds_sign L g false t K).mp j
  obtain ⟨c,_,i,k⟩ := g.directed _ h _ ha
  exact ⟨c,(L.edge _ _).mpr i,.inl ((assertion (ordered L) false).mpr
    (lower_sign L false m₀ k))⟩

end IU13B1.Guard
