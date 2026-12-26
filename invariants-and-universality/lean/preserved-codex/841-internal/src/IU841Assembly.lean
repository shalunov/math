import IU841Extrema

/-! The four attained values and the common quantifier order.
This module proves a reduction and keeps the missing source obligations visible. -/
open FirstOrder
namespace IU841.Data
universe u
variable {M : Type u} [Language.graph.Structure M]
  {d : Data M} {K L R P T D Z H m e : M}

structure Addition (d : Data M) : Prop where
  unique : ∀ a b x y, d.plus a b x → d.plus a b y → x = y
  right : ∀ a b c x, d.plus a b x → d.plus a c x → b = c
  dirac : ∀ t, E t d.C → ∀ v, d.num v →
    ∃ r, d.law d.bor r ∧ ap r d.C v ∧
      ∀ a u, ap r a u → (E t a → u = v) ∧ (¬ E t a → u = d.O)

theorem Inputs.nonemptyY (h : d.Inputs K) : ∃ y, E y d.Y := by
  by_contra he
  have eq : d.Y = d.z := h.zf.ext _ _ fun y =>
    ⟨fun hy => (he ⟨y,hy⟩).elim,fun hy => ((h.zf.empty _).mp hy).elim⟩
  have unit := h.prior.2
  rw [eq] at unit
  exact h.one_ne_zero (apUnique h.prior.1.1 unit h.prior.1.2.1)

theorem massIdentity (h : d.Inputs K) (hd : sub D d.Y)
    (res : restrictOff K R D) (hm : ap R d.Y m) (he : ap K D e) : d.plus m e d.I := by
  obtain ⟨b,hb,hv⟩ := res d.Y m hm
  obtain ⟨u,v,hu,hv',hplus⟩ := h.prior.1.2.2.1 b D m e hv he (by
    rintro ⟨t,ht,hh⟩
    exact ((hb t).mp ht).2 hh)
  have eq : u = d.Y := by
    apply h.zf.ext
    intro y
    rw [hu y]
    change (E y b ∨ E y D) ↔ E y d.Y
    rw [hb y]
    change ((E y d.Y ∧ ¬ E y D) ∨ E y D) ↔ E y d.Y
    exact ⟨fun hh => hh.elim And.left (hd _),fun hy =>
      (Classical.em (E y D)).elim Or.inr (fun hn => .inl ⟨hy,hn⟩)⟩
  rw [eq] at hv'
  exact (apUnique h.prior.1.1 hv' h.prior.2) ▸ hplus

theorem fill (h : d.Inputs K) (reg : d.Regularity) (f : d.FiniteOps)
    (n : d.Numeric) (p : d.Addition)
    (hr : d.represented R) (hm : ap R d.Y m) (he : d.plus m e d.I) :
    ∃ U, d.represented U ∧ d.prob d.Y U ∧ below R U := by
  obtain ⟨y,hy⟩ := h.nonemptyY
  obtain ⟨t,ht⟩ := (h.fibers y hy).1
  obtain ⟨r,hr',hval,_⟩ := p.dirac t (apTyped h.quotientMap.1 ht).1 e he.2.1
  obtain ⟨B,hb,htr⟩ := reg.traceExists r hr'
  obtain ⟨v,_,hv⟩ := hb.val (subRefl _)
  have eq := apUnique hr'.1 (h.traceMass hr' htr hv) hval
  obtain rfl := eq
  obtain ⟨U,hu,add⟩ := f.addRep R B hr ⟨hb,r,hr',htr⟩
  have hf : d.finite U := hu.1
  obtain ⟨w,_,hw⟩ := hf.val (subRefl _)
  have eq' := p.unique _ _ _ _ (add _ _ _ _ hm hv hw) he
  refine ⟨U,hu,⟨hu.1,eq' ▸ hw⟩,?_⟩
  intro a x z hx hz
  obtain ⟨u,_,hu'⟩ := hb.val (apTyped hf.1.1 hz).1
  exact (f.cancel _ _ _ (n.swap _ _ _ (add _ _ _ _ hx hu' hz))).2.2

theorem massInterval (reg : d.Regularity) (f : d.FiniteOps) (p : d.Addition)
    (hr : d.finite R) (hk : d.prob d.Y K) (hb : below R K)
    (hm : ap R d.Y m) (he : d.plus m e d.I)
    {a x y : M} (hx : ap R a x) (hy : ap K a y) : d.within x y e := by
  obtain ⟨S,hs,add⟩ := f.subtract K R hk.1 hr hb
  obtain ⟨u,_,hu⟩ := hs.val (subRefl _)
  have eq := p.right _ _ _ _ (add _ _ _ _ hm hu hk.2) he
  rw [eq] at hu
  have ha := (apTyped hr.1.1 hx).1
  obtain ⟨v,_,hv⟩ := hs.val ha
  exact ⟨v,add _ _ _ _ hx hv hy,reg.mono _ hs a d.Y v e hv hu ha⟩

theorem distanceBelow (h : d.Inputs K) (hl : d.fair L)
    (i : d.Integration L) (a : d.SquareAnalysis L) (f : d.FiniteOps) (n : d.Numeric)
    (ha : d.AB L K T D Z) (he : ap K D e) (hp : d.represented P)
    {v : M} (hv : d.tv K P v) : le e v := by
  obtain ⟨_,_,⟨b,hb,hx⟩,⟨c,hc,hy⟩⟩ := h.witness hl
    ((i.ideals K h.prior.1).inter (agreeMass h f ha he) (representedNoHit h i a hp T ha.1))
  obtain rfl := h.zf.unique hb hc
  exact hv.2.1 _ ⟨b,e,d.O,hx,hy,.inr (n.addZero _ (apTyped h.prior.1.1.1 he).2)⟩

theorem minimum (h : d.Inputs K) (hl : d.fair L)
    (i : d.Integration L) (a : d.SquareAnalysis L) (f : d.FiniteOps)
    (reg : d.Regularity) (n : d.Numeric) (p : d.Addition)
    (ha : d.AB L K T D Z) (lr : d.largest K R) (hm : ap R d.Y m)
    (he : d.plus m e d.I) (hd : ap K D e) :
    (∃ U, d.prob d.Y U ∧ d.represented U ∧ d.tv K U e) ∧
    ∀ U, d.prob d.Y U → d.represented U → ∃ v, d.tv K U v ∧ le e v := by
  constructor
  · obtain ⟨U,hu,hp,hb⟩ := fill h reg f n p lr.1 hm he
    obtain ⟨v,hv⟩ := n.tvSup K U h.prior hp
    have low := distanceBelow h hl i a f n ha hd hu hv
    have high : le v e := by
      apply hv.2.2 e he.2.1
      rintro w ⟨b,x,y,hx,hy,hw⟩
      have hr : d.finite R := lr.1.1
      obtain ⟨z,_,hz⟩ := hr.val (apTyped h.prior.1.1.1 hx).1
      exact n.box z x y e w (massInterval reg f p hr h.prior lr.2.1 hm he hz hx)
        (massInterval reg f p hr hp hb hm he hz hy) hw
    exact ⟨U,hp,hu,h.anti hv.1 he.2.1 high low ▸ hv⟩
  · intro U hp hu
    obtain ⟨v,hv⟩ := n.tvSup K U h.prior hp
    exact ⟨v,hv,distanceBelow h hl i a f n ha hd hu hv⟩

theorem forPrior (h : d.Inputs K) (hl : d.fair L)
    (i : d.Integration L) (a : d.SquareAnalysis L) (f : d.FiniteOps)
    (reg : d.Regularity) (n : d.Numeric) (p : d.Addition)
    (pr : d.Protected L) (ha : d.AB L K T D Z) (hav : d.Avoids L K D) :
    d.result L T D Z K := by
  obtain ⟨R,lr,hres⟩ := restrictionLargest h hl i a f reg pr ha hav
  have hr : d.finite R := lr.1.1
  have hk : d.finite K := h.prior.1
  obtain ⟨m,_,hm⟩ := hr.val (subRefl _)
  obtain ⟨e,_,hd⟩ := hk.val ha.2.1
  have he := massIdentity h ha.2.1 hres hm hd
  have cap' := capacityAttained h reg lr hm
  have ht := constantScore h i f ha hd
  have min' := minimum h hl i a f reg n p ha lr hm he hd
  refine ⟨R,m,e,lr.1,lr.2.1,lr.2.2,hres,hm,he,cap'.1,cap'.2,
    min'.1,min'.2,eventOfScore h i n ha.1 ht,?_,ht,?_,ha.2.2.2.2⟩
  · intro H hh
    obtain ⟨x,hx⟩ := i.rows K hk H hh
    obtain ⟨y,hy⟩ := i.cols K hk H hh
    obtain ⟨v,hv⟩ := n.distance _ _ (integralNum hx) (integralNum hy)
    have hg : d.gap L K H v := ⟨x,y,hx,hy,hv⟩
    exact ⟨v,hg,gapBound h a i n lr hm he hh hg⟩
  · intro V hv
    obtain ⟨G,hg,hc⟩ := h.hitEvent V
    obtain ⟨x,hx⟩ := i.rows K hk G hg
    have hs := scoreOfRow hc hx
    obtain ⟨B,hb,hg'⟩ := eventOfScore h i n hv hs
    exact ⟨x,hs,gapBound h a i n lr hm he hb hg'⟩

/-- Conditional reduction only. Each argument refers to the one fixed
structure. In particular, no choice of a new universe is allowed for η. -/
theorem assemble (h : d.Inputs K) (hl : d.fair L)
    (tape : d.TapeAnalysis L K) (codes : d.CodeInputs L K)
    (i : d.Integration L) (a : d.SquareAnalysis L) (f : d.FiniteOps)
    (reg : d.Regularity) (n : d.Numeric) (p : d.Addition)
    (pr : d.Protected L) : d.conclusion K := by
  obtain ⟨T,D,Z,_,_,ha,hav,hall⟩ := commonAndAvoidance h tape codes
  refine ⟨L,T,D,Z,hl,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2.1,
    forPrior h hl i a f reg n p pr ha hav,?_⟩
  intro η hη hac
  have h' : d.Inputs η := { h with prior := hη }
  exact forPrior h' hl i a f reg n p pr (hall η hac).1 (hall η hac).2

end IU841.Data
