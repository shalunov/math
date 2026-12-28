import RiseCollect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}


def Route (V : ZFCModel.{0}) (Ω H F i z : V.obj) :=
  ∃ a x y t f, i = V.ordered t y ∧ t = V.ordered a x ∧ V.mem a Ω ∧ V.mem x H ∧
    V.atPair F a f ∧ ∃ r, r = V.ordered x y ∧ V.atPair f r z

def AllCuts (V : ZFCModel.{0}) (P L A : V.obj) :=
  ∀ a, V.mem a A → V.mem a V.omegaTwo → Propagate V P L a A

theorem indexed_rules (sys : Construction.System V P L T D₀ φ₀ ψ₀)
    (h : Universe V k χ H) (i : V.mem P H) (j : V.mem Y H) (d : Supplies V P Y) :
    Enough V H (fun A => Guard V V.omega A → AllCuts V P L A) := by
  obtain ⟨F,B,m,ops⟩ := collect_rules sys h i j d
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨g,r⟩ := V.relate T H (push V.omegaTwo (push H (V.env F)))
    (fun s => Route V (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold Route; int16410)
  change V.Rel T H g (Route V V.omegaTwo H F) at r
  refine ⟨g,?_,?_⟩
  · intro x y hx hy U b
    have c := (t _).mpr ⟨_,_,hx,hy,rfl⟩
    have read (z) (hz : V.mem z U) := (r.2 _ _ c ((b _).mp hz).1).mp ((b _).mp hz).2
    by_cases p : ∃ z, V.mem z U
    · obtain ⟨z,hz⟩ := p
      obtain ⟨a,u,_,_,_,e,rfl,ha,hu,_⟩ := read z hz
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
      obtain ⟨C₁,w,q⟩ := rule_fiber (V := V) (H := H) (f := V.app F a) (ops a ha).1 hu hy
      refine ZFCModel.trans (sub_bound ?_) w
      intro l hl
      obtain ⟨_,_,_,_,_,f₀,rfl,_,_,k₀,_,rfl,v⟩ := read l hl
      obtain ⟨m₀,rfl⟩ := ordered_inj (M := V) f₀
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) m₀
      exact (q _).mpr ⟨((b _).mp hl).1,by rwa [map_at m k₀]⟩
    exact sub_bound fun z hz => (p ⟨z,hz⟩).elim
  intro A sub w guard a ia ha
  refine (ops a ha).2 _ sub ⟨refl _,?_⟩ guard
  intro x y z hx hy hz h₀
  have xy := guard.2.2 _ _ ia hx
  exact w.2 _ _ _ xy hy hz ((r.2 _ _ ((t _).mpr ⟨_,_,sub _ xy,sub _ hy,rfl⟩) hz).mpr
    ⟨a,x,y,_,_,rfl,rfl,ha,sub _ hx,(m.2 _ ha).2,_,rfl,h₀⟩)

end IU13B2.Dyadic.InternalTree.Rise
