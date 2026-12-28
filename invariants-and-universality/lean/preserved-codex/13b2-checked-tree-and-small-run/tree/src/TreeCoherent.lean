import TreeUniversalLaw
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension IU11121.Forcing.Syntax
namespace SyntaxAll

variable {O : IU11121.Forcing.Order V.toSets} (B : Presentation O)
variable {G : Set V.obj} (h : Generic O G) {o : V.obj}

theorem forced_not [Countable V.obj] (s : Nat → V.obj) (φ : Formula)
    (_v : O.valid p) (all : ∀ {G : Set V.obj}, ∀ g : Generic O G,
      p ∈ G → (.imp φ .bot : Formula).holds g.mem (g.name ∘ s)) :
    Forces O s (.imp φ .bot) p := by
  intro q l f
  obtain ⟨G,g,k⟩ := generate O l.1
  exact False.elim (all g (g.weaker _ k _ l) ((g.truth s φ).mpr ⟨_,k,f⟩))

theorem edge_test {a : (extension B h).obj} (hp : p ∈ G) (j : h.name R = a)
    (l : test V B.edges R p x y) :
    (extension B h).atPair a (h.name x) (h.name y) := by
  rw [←j]
  exact (holds_entry (extension B h).toSets (h.name ∘ Arg V R x y)
    (extension B h).laws 0 1 2).mp ((satisfaction B h _ _).mpr ⟨_,hp,l⟩)

theorem countable_coherent [Countable V.obj] {ψ : Formula} (j : Describes Graph ψ) :
    Coherent V ψ V.omega V.empty := by
  intro P E r o z R w b d p x y t v l m
  obtain ⟨O,B,rfl,rfl⟩ := realize r
  have u := (B.valid p).mp v
  apply (interpret_iff B _ _ u).mpr
  apply forced_not _ _ u
  intro G g hp
  obtain ⟨A⟩ := stock_exists (extension B g)
  obtain ⟨W,c⟩ := clean_exists A
  have val := evaluated B g j d w b W.edges (graph_clean A W c)
  have i := (W.edge _ _).mp (edge_test B g hp val l)
  have k := (W.edge _ _).mp (edge_test B g hp val m)
  apply (holds_entry (extension B g).toSets (g.name ∘ Arg V R x t)
    (extension B g).laws 0 1 2).mpr
  change (extension B g).atPair (g.name R) (g.name x) (g.name t)
  rw [val]
  exact (W.edge _ _).mpr (i.trans k)

theorem coherent (V : ZFCModel.{0}) {ψ : Formula} (j : Describes Graph ψ) :
    Coherent V ψ V.omega V.empty :=
  lift_coherence V ψ (fun _ c => by exact countable_coherent j)
end SyntaxAll

end IU13B2.Dyadic.InternalTree
