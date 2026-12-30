import IU13BMountRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {Q κ Λ E F H T R P G σ ρ : M.obj}

/-- Bind the raw table laws to the very same collapse graph. -/
structure Plane (M : ZFCModel.{0}) (Q κ Λ E F H T R P G : M.obj) : Prop extends
    Carrier M Q κ Λ E F T R P G where
  cube : Cube M κ Λ E F H
  rect : Rectangles M Q κ E F
  dom : TestDomain M Q κ F
  loc : Local M Q
  bounds : Bounds M Q
  crit : M.mem κ Q
  full : M.atPair E κ Λ
  eq : ∀ p q, M.mem p T → M.mem q T → (M.app G p = M.app G q ↔ ShortExtenderRead M F p q true)
  edge : ∀ p q, M.mem p T → M.mem q T → (M.mem (M.app G p) (M.app G q) ↔ ShortExtenderRead M F p q false)

def ev (M : ZFCModel.{0}) (G f a : M.obj) := M.app G (M.ordered f a)
namespace Plane
variable (p : Plane M Q κ Λ E F H T R P G) {s : Row M} {f g a b x D A : M.obj}
include p

theorem atomic (w : Within M Λ s) (i j : Fin 3)
    (u : Entry M Q κ Λ E f (s i)) (v : Entry M Q κ Λ E g (s j)) (z : Bool) :
    Cell M H κ s (fun r => testAt M z (ev M G f (s i)) (ev M G g (s j)) ↔
      testAt M z (M.app f (r i)) (M.app g (r j))) := by
  refine (p.cube.atomic w p.rect p.dom i j u v z).imply (fun r k => Iff.trans ?_ k)
  cases z
  · exact p.edge _ _ (u.stock p.terms) (v.stock p.terms)
  exact p.eq _ _ (u.stock p.terms) (v.stock p.terms)

theorem term (xq : M.mem x P) : ∃ f a, Entry M Q κ Λ E f a ∧ ev M G f a = x := by
  obtain ⟨u,ut,rfl⟩ := p.onto _ xq
  obtain ⟨f,a,rfl,e⟩ := entry p.terms ut
  exact ⟨_,_,e,rfl⟩

theorem at_term (e : Entry M Q κ Λ E f a) : M.mem (ev M G f a) P :=
  (p.map.2 _ (e.stock p.terms)).1

theorem const (xq : M.mem x Q) : ∃ f, M.mem f Q ∧ M.Map f κ Q ∧ ∀ i, M.mem i κ → M.app f i = x := by
  obtain ⟨f,fq,m,v⟩ := p.loc.choice (fun _ c _ y => y = c) (equal M 5 2)
    _ p.crit _ (p.loc.pair xq xq) _ xq (fun _ _ => ⟨x,(M.laws.pair_spec _ _ _).mpr (.inl rfl),rfl⟩)
  exact ⟨_,fq,⟨m.1,fun i ik => ⟨(v _ ik).symm ▸ xq,(m.2 _ ik).2⟩⟩,v⟩

theorem total (fq : M.mem f Q) (m : M.Map f κ Q) (aL : M.mem a Λ) :
    Entry M Q κ Λ E f a :=
  ⟨fq,aL,κ,Λ,⟨fun _ i => i,LevyGraph.of_map m⟩,p.full,aL⟩

theorem pair (u : Entry M Q κ Λ E f a) (v : Entry M Q κ Λ E g a)
    (ax : M.mem x Q) (mt : M.Map x D Q) (dk : M.sub D κ)
    (ad : M.atPair E D A) (aa : M.mem a A)
    (val : ∀ i, M.mem i D → M.app x i = M.pair (M.app f i) (M.app g i)) :
    ev M G x a = M.pair (ev M G f a) (ev M G g a) := by
  have d : Entry M Q κ Λ E x a := ⟨ax,u.2.1,_,_,⟨dk,LevyGraph.of_map mt⟩,ad,aa⟩
  apply M.laws.ext
  intro y
  rw [M.laws.pair_spec]
  by_cases yp : M.mem y P
  · obtain ⟨z,b,t,rfl⟩ := p.term yp
    have w := triple_in t.2.1 u.2.1 u.2.1
    have both := p.cube.meet w (p.atomic w 0 1 t u true) (p.atomic w 0 1 t v true)
    obtain ⟨r,_,ok,e,e₁,e₂⟩ := p.cube.realize (p.cube.meet w (p.cube.valid w 1 d)
      (p.cube.meet w (p.atomic w 0 1 t d false) both)) w
    change M.mem (ev M G z b) (ev M G x a) ↔ M.mem (M.app z (r 0)) (M.app x (r 1)) at e
    rw [e,val _ (pair_domain mt ok).1,M.laws.pair_spec]
    exact or_congr e₁.symm e₂.symm
  exact ⟨fun h => (yp (p.trans _ (p.at_term d) _ h)).elim, fun h =>
    h.elim (fun eq => (yp (eq.symm ▸ p.at_term u)).elim) (fun eq => (yp (eq.symm ▸ p.at_term v)).elim)⟩

end Plane
end IU13B1.Neeman
