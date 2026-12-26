import Countable621

open IU16410
namespace IU621
universe u

def InSquare (M : Sets.{u}) (a t : M.obj) : Prop :=
  ∃ x y, M.mem x a ∧ M.mem y a ∧ t = M.ordered x y

def Least (M : Sets.{u}) (r s x : M.obj) : Prop :=
  M.mem x s ∧ ∀ y, M.mem y s → ¬ M.atPair r y x

/-- All subsets tested for well-foundedness are in the model. -/
structure WO (M : Sets.{u}) (r a : M.obj) : Prop where
  pairs : ∀ t, M.mem t r → InSquare M a t
  irrefl : ∀ x, M.mem x a → ¬ M.atPair r x x
  trans : ∀ x y z, M.mem x a → M.mem y a → M.mem z a →
    M.atPair r x y → M.atPair r y z → M.atPair r x z
  compare : ∀ x y, M.mem x a → M.mem y a → x = y ∨ M.atPair r x y ∨ M.atPair r y x
  least : ∀ s, M.sub s a → (∃ x, M.mem x s) → ∃ x, Least M r s x

def TCOrders (M : Sets.{u}) (S : M.obj) : Prop :=
  ∃ f b, M.Map f S b ∧ ∀ a, M.mem a S → ∃ t, TC M a t ∧ WO M (M.app f a) t

def Orders (M : Sets.{u}) (S : M.obj) : Prop :=
  ∃ g b, M.Map g S b ∧ ∀ a, M.mem a S → WO M (M.app g a) a

/-- The full mathematical output expected from 6.1.1. This is a proposition,
not a proof of 6.1.1 or a definition of determinacy. -/
def SharpHC (M : Sets.{u}) (q : M.obj) : Prop :=
  ∃ w₁ W, M.Next M.omega w₁ ∧
    (∀ a, M.mem a W ↔ M.sub a w₁ ∧ M.AtMost a M.omega) ∧
    (∀ a, M.mem a W → HC M a) ∧
    (∀ S, (∀ a, M.mem a S → HC M a) →
      (¬ M.AtMost q S ↔ TCOrders M S) ∧ (TCOrders M S ↔ M.AtMost S W)) ∧
    ¬ M.AtMost q W

variable {M : Sets.{u}} {S a b t r u' k E i q : M.obj}

theorem ZF.squareDef (h : ZF M) : D2 M (InSquare M) := by
  intro C a t ha ht
  unfold InSquare
  apply Ctx.ex
  apply Ctx.ex
  have va := Ctx.lift (Ctx.lift ha)
  exact Ctx.conj (Ctx.mem (Ctx.lift C.head) va) (Ctx.conj (Ctx.mem C.next.head va)
    (Ctx.orderedEq h (Ctx.lift (Ctx.lift ht)) (Ctx.lift C.head) C.next.head))

theorem WO.restrict (w : WO M u' t) (sub : M.sub a t)
    (cut : ∀ z, M.mem z r ↔ M.mem z u' ∧ InSquare M a z) : WO M r a := by
  have e {x y} (hx : M.mem x a) (hy : M.mem y a) :
      M.atPair r x y ↔ M.atPair u' x y :=
    (cut _).trans ⟨And.left,fun hu => ⟨hu,x,y,hx,hy,rfl⟩⟩
  refine ⟨fun _ hz => ((cut _).mp hz).2,
    fun _ hx f => w.irrefl _ (sub _ hx) ((e hx hx).mp f),?_,?_,?_⟩
  · intro x y z hx hy hz f g
    exact (e hx hz).mpr (w.trans _ _ _ (sub _ hx) (sub _ hy) (sub _ hz)
      ((e hx hy).mp f) ((e hy hz).mp g))
  · intro x y hx hy
    rw [e hx hy,e hy hx]
    exact w.compare _ _ (sub _ hx) (sub _ hy)
  · intro s ss ne
    obtain ⟨x,hx,hmin⟩ := w.least s (fun _ hy => sub _ (ss _ hy)) ne
    exact ⟨x,hx,fun y hy f => hmin y hy ((e (ss _ hy) (ss _ hx)).mp f)⟩

theorem TCOrders.restrict (w : TCOrders M S) (h : ZF M)
    (sub : ∀ a, M.mem a S → M.sub a (Cantor M)) : Orders M S := by
  obtain ⟨f,b,mf,hf⟩ := w
  let R := fun a r => ∃ v, M.atPair f a v ∧
    ∀ t, M.mem t r ↔ M.mem t v ∧ InSquare M a t
  have dr : D2 M R := by
    intro C a r ha hr
    unfold R
    apply Ctx.ex
    refine Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift ha) C.head) ?_
    apply Ctx.all
    exact Ctx.iff (Ctx.mem C.next.head (Ctx.lift (Ctx.lift hr)))
      (Ctx.conj (Ctx.mem C.next.head (Ctx.lift C.head))
        (h.squareDef _ _ _ (Ctx.lift (Ctx.lift ha)) C.next.head))
  obtain ⟨g,mg,ev⟩ := h.graph S (M.power (box M (Cantor M) (Cantor M))) dr (by
    intro a ha
    obtain ⟨r,cut⟩ := h.sep (M.app f a) (P := InSquare M a)
      (fun C _ ht => h.squareDef _ _ _ (C.const _) ht)
    refine ⟨r,(h.power _ _).mpr ?_,⟨_,(mf.2 _ ha).2,cut⟩,?_⟩
    · intro t ht
      obtain ⟨x,y,hx,hy,rfl⟩ := ((cut t).mp ht).2
      exact h.in_box (sub _ ha _ hx) (sub _ ha _ hy)
    · rintro z _ ⟨v,hv,hz⟩
      rw [← (h.map_eval mf hv).2] at hz
      exact h.ext _ _ (fun t => (hz t).trans (cut t).symm))
  refine ⟨g,_,mg,?_⟩
  intro a ha
  obtain ⟨v,hv,cut⟩ := ev _ ha
  rw [← (h.map_eval mf hv).2] at cut
  obtain ⟨t,ht,wt⟩ := hf _ ha
  exact wt.restrict (ht.1 a ht.2.1) cut

theorem Orders.select (w : Orders M S) (h : ZF M)
    (sub : ∀ a, M.mem a S → M.sub a (Cantor M))
    (ne : ∀ a, M.mem a S → ∃ x, M.mem x a) : Selection M S := by
  obtain ⟨g,b,mg,wg⟩ := w
  let R := fun a x => ∃ r, M.atPair g a r ∧ Least M r a x
  have dr : D2 M R := by
    intro C a x ha hx
    unfold R Least
    apply Ctx.ex
    refine Ctx.conj (Ctx.edge h (Ctx.const _ _) (Ctx.lift ha) C.head)
      (Ctx.conj (Ctx.mem (Ctx.lift hx) (Ctx.lift ha)) ?_)
    apply Ctx.all
    exact Ctx.imp (Ctx.mem C.next.head (Ctx.lift (Ctx.lift ha)))
      (Ctx.neg (Ctx.edge h (Ctx.lift C.head) C.next.head (Ctx.lift (Ctx.lift hx))))
  obtain ⟨s,ms,ev⟩ := h.graph S (Cantor M) dr (by
    intro a ha
    obtain ⟨x,hx,ex⟩ := (wg a ha).least a (fun _ e => e) (ne a ha)
    refine ⟨x,sub _ ha _ hx,⟨_,(mg.2 _ ha).2,hx,ex⟩,?_⟩
    rintro y _ ⟨r,er,hy,ey⟩
    rw [← (h.map_eval mg er).2] at ey
    exact ((wg a ha).compare y x hy hx).resolve_right
      (fun e => e.elim (ex y hy) (ey x hx)))
  refine ⟨s,ms,?_⟩
  intro a ha
  obtain ⟨_,_,hx,_⟩ := ev _ ha
  exact hx

theorem Rows.hc (hr : Rows M k E) (h : ZF M) (hi : M.mem i k)
    (ha : RowClass M E i a) : HC M a := by
  obtain ⟨x,hx,e⟩ := hr.read h ha
  exact h.hc ha.sub ((hr.equiv i hi).small _ _ hx e)

/-- The untagged union is one argument of the sharp bound. -/
theorem Rows.choose (hr : Rows M k E) (h : ZF M) (hs : Family M k E S)
    (sharp : SharpHC M q) (omitQ : ¬ M.AtMost q S) : Orders M S ∧ Selection M S := by
  have sub (a) (ha : M.mem a S) : M.sub a (Cantor M) := by
    obtain ⟨_,_,c⟩ := (hs a).mp ha
    exact c.sub
  have hc (a) (ha : M.mem a S) : HC M a := by
    obtain ⟨_,hi,c⟩ := (hs a).mp ha
    exact hr.hc h hi c
  obtain ⟨_,_,_,_,_,dich,_⟩ := sharp
  have w := ((dich S hc).1.mp omitQ).restrict h sub
  refine ⟨w,w.select h sub ?_⟩
  intro a ha
  obtain ⟨_,hi,c⟩ := (hs a).mp ha
  obtain ⟨x,hx,_⟩ := hr.inhabited h hi c
  exact ⟨x,hx⟩

theorem Rows.badRow (hr : Rows M k E) (h : ZF M) (sharp : SharpHC M q)
    (fail : ¬ Classifiable M k E) :
    ∃ i r, M.mem i k ∧ Row M E i r ∧ ¬ M.AtMost r (Cantor M) ∧ M.AtMost q r := by
  apply Classical.byContradiction
  intro no
  apply fail
  intro i hi r row
  apply Classical.byContradiction
  intro bad
  have omitQ : ¬ M.AtMost q r := fun inj => no ⟨i,r,hi,row,bad,inj⟩
  have sub (a) (ha : M.mem a r) := ((row _).mp ha).sub
  have hc (a) (ha : M.mem a r) := hr.hc h hi ((row _).mp ha)
  obtain ⟨_,_,_,_,_,dich,_⟩ := sharp
  have w := ((dich r hc).1.mp omitQ).restrict h sub
  obtain ⟨s,ms,sel⟩ := w.select h sub (by
    intro a ha
    obtain ⟨x,hx,_⟩ := hr.inhabited h hi ((row _).mp ha)
    exact ⟨x,hx⟩)
  apply bad
  refine ⟨s,ms,?_⟩
  intro a b ha hb e
  exact hr.unique h hi ((row _).mp ha) ((row _).mp hb) (sel a ha) (e.symm ▸ sel b hb)

end IU621
