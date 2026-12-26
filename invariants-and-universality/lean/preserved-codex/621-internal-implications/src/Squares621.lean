import Weave621
open IU16410
namespace IU621
universe u
variable {M : Sets.{u}} {P D f x a b z : M.obj}

def ApplyPair (M : Sets.{u}) (f a b z : M.obj) : Prop :=
  ∃ r s, M.atPair f a r ∧ M.atPair f b s ∧ z = M.ordered r s

theorem ZF.applyPairDef (h : ZF M) (f : M.obj) : D3 M (ApplyPair M f) := by
  intro C a b z ha hb hz
  unfold ApplyPair
  apply Ctx.ex
  apply Ctx.ex
  have r := Ctx.lift C.head
  have s := C.next.head
  exact Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift ha)) r)
    (Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift (Ctx.lift hb)) s)
      (Ctx.orderedEq h (Ctx.lift (Ctx.lift hz)) r s))

theorem ApplyPair.eval (p : ApplyPair M f a b z) (h : ZF M) (u : Homeo M P f) :
    z = M.ordered (M.app f a) (M.app f b) := by
  obtain ⟨_,_,ar,bs,e⟩ := p
  rw [(h.map_eval u.map ar).2,(h.map_eval u.map bs).2]
  exact e

theorem Homeo.pairGraph (u : Homeo M P f) (h : ZF M) (prod : Product M P P D) :
    ∃ g, M.Map g (Cantor M) D ∧ ∀ x a b, M.mem x (Cantor M) →
      M.mem a (Cantor M) → M.mem b (Cantor M) → Weave M x a b →
      M.app g x = M.ordered (M.app f a) (M.app f b) := by
  let R := fun x z => ∃ a b, M.mem a (Cantor M) ∧ M.mem b (Cantor M) ∧
    Weave M x a b ∧ ApplyPair M f a b z
  have dr : D2 M R := by
    intro C x z hx hz
    unfold R
    apply Ctx.ex
    apply Ctx.ex
    have a := Ctx.lift C.head
    have b := C.next.head
    exact Ctx.conj (Ctx.mem a (Ctx.const _ _)) (Ctx.conj (Ctx.mem b (Ctx.const _ _))
      (Ctx.conj (h.weaveDef _ _ _ _ (Ctx.lift (Ctx.lift hx)) a b)
        (h.applyPairDef _ _ _ _ _ a b (Ctx.lift (Ctx.lift hz)))))
  have eval {x a b z} (ha : M.mem a (Cantor M)) (hb : M.mem b (Cantor M))
      (w : Weave M x a b) (e : R x z) : z = M.ordered (M.app f a) (M.app f b) := by
    obtain ⟨_,_,hc,hd,r,t⟩ := e
    obtain ⟨rfl,rfl⟩ := w.det r h ha hb hc hd
    exact t.eval h u
  obtain ⟨g,mg,ev⟩ := h.graph (Cantor M) D dr (by
    intro x _
    obtain ⟨a,b,ha,hb,w⟩ := h.unweave x
    obtain ⟨r,e⟩ := u.map.2 _ ha
    obtain ⟨s,k⟩ := u.map.2 _ hb
    exact ⟨_,(prod.pair h).mpr ⟨r,s⟩,⟨a,b,ha,hb,w,_,_,e,k,rfl⟩,
      fun _ _ z => eval ha hb w z⟩)
  exact ⟨g,mg,fun _ _ _ hx ha hb w => eval ha hb w (ev _ hx)⟩

/-- The previously open perfect-square input holds in pure internal ZF. -/
theorem ZF.perfectSquares (h : ZF M) : PerfectSquares M := by
  intro P pp
  obtain ⟨f,u,_⟩ := h.perfectHomeo pp
  obtain ⟨D,prod⟩ := h.product P P
  obtain ⟨g,mg,ev⟩ := u.pairGraph h prod
  refine ⟨D,g,prod,⟨mg,?_,?_⟩,?_,?_⟩
  · intro x r s n hx ex hn
    obtain ⟨a,b,ha,hb,w⟩ := h.unweave x
    obtain ⟨rfl,rfl⟩ := h.ordered_inj (ex.symm.trans (ev _ _ _ hx ha hb w))
    obtain ⟨m,hm,t⟩ := h.twiceTotal _ hn
    refine ⟨m,hm,?_⟩
    intro y v z hy ey e
    obtain ⟨c,d,hc,hd,p⟩ := h.unweave y
    obtain ⟨rfl,rfl⟩ := h.ordered_inj (ey.symm.trans (ev _ _ _ hy hc hd p))
    obtain ⟨ac,bd⟩ := w.parts p h hn t e
    exact ⟨u.forward _ _ _ ha hc hn ac,u.forward _ _ _ hb hd hn bd⟩
  · intro x r s n hx ex hn
    obtain ⟨a,b,ha,hb,w⟩ := h.unweave x
    obtain ⟨rfl,rfl⟩ := h.ordered_inj (ex.symm.trans (ev _ _ _ hx ha hb w))
    obtain ⟨l,hl,left⟩ := u.backward _ _ ha hn
    obtain ⟨k,hk,right⟩ := u.backward _ _ hb hn
    obtain ⟨m,hm,lm,km⟩ := h.upper hl hk
    refine ⟨m,hm,?_⟩
    intro v z hv hz e r
    obtain ⟨c,hc,rfl⟩ := u.onto v hv
    obtain ⟨d,hd,rfl⟩ := u.onto z hz
    obtain ⟨y,hy,p⟩ := h.weave c d
    exact ⟨y,hy,w.whole p h hn (left _ hc (e.cut lm)) (right _ hd (r.cut km)),ev _ _ _ hy hc hd p⟩
  · intro x y hx hy eq
    obtain ⟨a,b,ha,hb,w⟩ := h.unweave x
    obtain ⟨c,d,hc,hd,p⟩ := h.unweave y
    rw [ev _ _ _ hx ha hb w,ev _ _ _ hy hc hd p] at eq
    obtain ⟨ac,bd⟩ := h.ordered_inj eq
    obtain rfl := u.inj _ _ ha hc ac
    obtain rfl := u.inj _ _ hb hd bd
    apply h.realExt hx hy
    intro i hi
    exact w.whole p h (h.next hi) (nearSelf _ _ _) (nearSelf _ _ _) i (h.succMem.mpr (.inr rfl))
  · intro t ht
    obtain ⟨r,s,hr,hs,rfl⟩ := (prod _).mp ht
    obtain ⟨a,ha,rfl⟩ := u.onto _ hr
    obtain ⟨b,hb,rfl⟩ := u.onto _ hs
    obtain ⟨x,hx,w⟩ := h.weave a b
    exact ⟨x,hx,ev _ _ _ hx ha hb w⟩

end IU621
