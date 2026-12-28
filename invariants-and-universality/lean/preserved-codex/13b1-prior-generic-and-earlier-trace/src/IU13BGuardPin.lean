import IU13BGuardActual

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

def Pin (M : ZFCModel.{0}) (C E D t K n : M.obj) :=
  ∃ a, Checked M C n a ∧ ∀ p, M.mem p C → Demand M E D p (fun q =>
    Opposes M E D q t K ∨ Affirms M E D q a t)

theorem upPin (M : ZFCModel.{0}) (C E D t K n : Nat) :
    Up M (fun s => Pin M (s C) (s E) (s D) (s t) (s K) (s n)) := by
  unfold Pin
  apply Up.some
  apply Up.both (upCheck M (C+1) (n+1) 0)
  apply Up.all
  · apply Up.guard (atom M 0 (C+2))
    apply upDemand
    exact (upOpposes M (E+4) (D+4) 0 (t+4) (K+4)).either (upAffirms M (E+4) (D+4) 0 3 (t+4))
  exact fun _ tr _ m _ y => tr _ (m (C+1)) _ (not_imp.mp y).1

theorem Pin.at_trace (h : Pin M C E D t K n)
    (l : Local M C E D G) (k : Visible ι I G) (hp : p ∈ G)
    (a : N.mem (interpret N I (ι.j t)) (interpret N I (ι.j K))) :
    N.mem (ι.j n) (interpret N I (ι.j t)) := by
  obtain ⟨x,c,f⟩ := h
  obtain ⟨q,hq,v|v⟩ := l.hit hp (f p (l.valid _ hp))
  · exact (no_value l k hq v a).elim
  have j := yes_value l k hq v
  rw [Sparse.label k hp (l.valid _ hp) c] at j
  exact j

theorem pin [Countable M.obj] (L : Presentation P)
    (all : ∀ {G}, ∀ g : Generic P G, g.mem (g.name t) (g.name K) →
      g.mem (check L g n) (g.name t)) :
    Pin M L.carrier L.edges (M.power L.carrier) t K n := by
  obtain ⟨a,c⟩ := labels_total M L.carrier n
  refine ⟨a,c,?_⟩
  intro p _
  apply demand (ordered L)
  · obtain ⟨φ,j,_⟩ := (upOpposes M 1 2 0 3 4).either (upAffirms M 1 2 0 5 3)
    let s := push L.edges (push (M.power L.carrier) (push t (push K (M.env a))))
    exact ⟨φ,s,fun i => (j (push i s)).symm⟩
  intro q eq
  obtain ⟨G,g,h⟩ := generate P ((L.edge _ _).mp eq).1
  by_cases j : g.mem (g.name t) (g.name K)
  · have k := all g j
    rw [check_eq L g c] at k
    obtain ⟨r,hr,m₀⟩ := (holds_mem L g a t).mp k
    obtain ⟨s,_,i,l⟩ := g.directed _ h _ hr
    exact ⟨s,(L.edge _ _).mpr i,.inr ((mirrors (ordered L)).mpr (lower_mem L m₀ l))⟩
  obtain ⟨a,ha,m₀⟩ := (holds_sign L g false t K).mp j
  obtain ⟨c,_,i,k⟩ := g.directed _ h _ ha
  exact ⟨c,(L.edge _ _).mpr i,.inl ((assertion (ordered L) false).mpr (lower_sign L false m₀ k))⟩

end IU13B1.Guard
