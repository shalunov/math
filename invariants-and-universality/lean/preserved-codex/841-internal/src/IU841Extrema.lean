import IU841Square

/-! Extrema for a fixed prior. Lower analytic inputs have no common-set,
restriction, optimality, or extremum fields. -/
open FirstOrder
namespace IU841.Data
universe u
variable {M : Type u} [Language.graph.Structure M]
  {d : Data M} {K L R P T D Z H m e : M}

def vertical (d : Data M) (T x t : M) :=
  E x d.C ∧ E t d.C ∧ ∀ n a, ap T n a → n ≠ d.z → rect a x t

theorem Inputs.verticalSet (h : d.Inputs K) (T : M) :
    ∃ G, rel (el d.C) (el d.C) G ∧ ∀ x t, ap G x t ↔ d.vertical T x t := by
  apply h.zf.graphSet (d.vertical T)
  · intro α x t hx ht
    unfold vertical
    apply Form.both (Form.mem hx (Form.param _))
    apply Form.both (Form.mem ht (Form.param _))
    apply Form.all
    apply Form.all
    exact Form.imp (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
      (Form.imp (Form.neg (Form.equal (Form.varAt _) (Form.param _)))
        (Form.rectDef (Form.varAt _) (Form.liftV (Form.liftV hx)) (Form.liftV (Form.liftV ht))))
  · exact fun _ _ he => ⟨he.1,he.2.1⟩

def within (d : Data M) (u v t : M) := ∃ w, d.plus u w v ∧ le w t

structure Numeric (d : Data M) : Prop where
  addZero : ∀ v, d.num v → d.plus d.O v v
  box : ∀ u a b t v, d.within u a t → d.within u b t → d.dist a b v → le v t
  distance : ∀ a b, d.num a → d.num b → ∃ v, d.dist a b v
  tvSup : ∀ A B, d.prob d.Y A → d.prob d.Y B → ∃ v, d.tv A B v
  swap : ∀ a b c, d.plus a b c → d.plus b a c

structure Integration (d : Data M) (L : M) : Prop where
  ideals : ∀ A, d.finite A → d.Ideals L A
  verticalNull : ∀ V, d.test L V → ∀ t, E t d.C →
      d.Null L (fun x => d.vertical V x t)
  countableNull : ∀ G, rel (el d.C) (el d.C) G →
    ∀ b, sub b d.C → ∀ f, fn (el b) d.N f →
      (∀ x t n, ap f x n → ap f t n → x = t) →
      (∀ t, E t b → d.Null L (fun x => ap G x t)) →
      d.Null L (fun x => ∃ t, E t b ∧ ap G x t)
  colZero : ∀ A, d.finite A → ∀ B, d.event B →
      (∀ y, E y d.Y → d.Null L (fun x => ap B x y)) → d.col L A B d.O
  rowNull : ∀ A, d.finite A → ∀ B, d.event B → d.row L A B d.O →
    d.AE L (fun x => read A (ap B x) d.O)
  const : ∀ A, d.finite A → ∀ B, d.event B → ∀ u, d.num u →
    d.AE L (fun x => read A (ap B x) u) → d.row L A B u
  rows : ∀ A, d.finite A → ∀ B, d.event B → ∃ u, d.row L A B u
  cols : ∀ A, d.finite A → ∀ B, d.event B → ∃ u, d.col L A B u
  rowInterval : ∀ A B, d.finite A → d.prob d.Y B → below A B →
    ∀ s t, ap A d.Y s → d.plus s t d.I → ∀ G, d.event G →
    ∀ a b, d.row L A G a → d.row L B G b → d.within a b t
  colInterval : ∀ A B, d.finite A → d.prob d.Y B → below A B →
    ∀ s t, ap A d.Y s → d.plus s t d.I → ∀ G, d.event G →
    ∀ a b, d.col L A G a → d.col L B G b → d.within a b t

theorem nullColumns (h : d.Inputs K) (i : d.Integration L) (ht : d.test L T)
    (he : ∀ x y, ap H x y ↔ E x d.C ∧ d.hit T x y) :
    ∀ y, E y d.Y → d.Null L (fun x => ap H x y) := by
  intro y hy
  obtain ⟨G,hg,hg'⟩ := h.verticalSet T
  obtain ⟨f,hf,hf'⟩ := (h.fibers y hy).2
  have defib : (Set.univ : Set M).Definable₁ Language.graph {t | ap d.q t y} :=
    Form.apDef (Form.param _) (Form.varAt (0 : Fin 1)) (Form.param _)
  obtain ⟨b,hb⟩ := h.zf.separation _ defib d.C
  have sb : sub b d.C := fun _ hu => ((hb _).mp hu).1
  have eq : (fun t => ap d.q t y) = el b := by
    apply funext
    intro t
    apply propext
    exact ⟨fun hq => (hb _).mpr ⟨(apTyped h.quotientMap.1 hq).1,hq⟩,
      fun hh => ((hb _).mp hh).2⟩
  rw [eq] at hf
  apply (i.countableNull G hg b sb f hf hf' ?_).mono
  · intro x hx
    obtain ⟨hx',t,hq,hr⟩ := (he x y).mp hx
    have hc := (apTyped h.quotientMap.1 hq).1
    exact ⟨t,(hb _).mpr ⟨hc,hq⟩,(hg' _ _).mpr ⟨hx',hc,hr⟩⟩
  · intro t ht'
    exact (i.verticalNull T ht t (sb t ht')).mono fun x hx => (hg' x t).mp hx

theorem representedNoHit (h : d.Inputs K) (i : d.Integration L)
    (a : d.SquareAnalysis L) (hr : d.represented R) : d.noHit L R := by
  intro V hv
  obtain ⟨G,hg,he⟩ := h.hitEvent V
  obtain ⟨u,hu⟩ := i.rows R hr.1 G hg
  have hc := i.colZero R hr.1 G hg (nullColumns h i hv he)
  obtain rfl' := h.commute a hr hg hu hc
  rw [rfl'] at hu
  refine (i.rowNull R hr.1 G hg hu).mono ?_
  intro x hx hs
  have eq : d.hit V x = ap G x := funext fun y =>
    propext ((he x y).trans (and_iff_right hx)).symm
  rw [eq]
  exact hs

theorem restrictionLargest (h : d.Inputs K) (hl : d.fair L)
    (i : d.Integration L) (a : d.SquareAnalysis L) (f : d.FiniteOps)
    (r : d.Regularity) (p : d.Protected L) (ha : d.AB L K T D Z)
    (hav : d.Avoids L K D) :
    ∃ R, d.largest K R ∧ restrictOff K R D := by
  obtain ⟨R,lr⟩ := p.comparison K h.prior
  obtain ⟨S,hs,hres⟩ := f.restrict K D h.prior.1 ha.2.1
  have hk : d.finite K := h.prior.1
  have kill := killCommon h hl f (i.ideals _ lr.1.1) lr.1.1 lr.2.1 ha
    (representedNoHit h i a lr.1 T ha.1)
  have low := supportedBound f hk lr.1.1 lr.2.1 hres kill
  have no := avoidsRestriction h (i.ideals _ hk) hs hres hav
  have eq := exhaust f r p lr hs (hk.restrictBound r hres) low no
  refine ⟨R,lr,?_⟩
  intro b x hx
  obtain ⟨y,_,hy⟩ := hs.val (apTyped lr.1.1.1.1 hx).1
  rw [eq b x y hx hy]
  exact hres _ _ hy

theorem agreeMass (h : d.Inputs K) (f : d.FiniteOps)
    (ha : d.AB L K T D Z) (he : ap K D e) :
    d.AE L (fun x => read K (d.hit T x) e) := by
  refine (h.sameAE ha).mono ?_
  intro x _ hn
  obtain ⟨b,hb,hs⟩ := h.sectionSet T x
  have hk : d.finite K := h.prior.1
  obtain ⟨v,_,hv⟩ := hk.val hb
  have eq := f.sameMass _ hk b D v e hv he (hn.mono
    (fun y hy hh => hy ((hs y).trans hh)))
  exact ⟨b,hs,eq ▸ hv⟩

theorem constantScore (h : d.Inputs K) (i : d.Integration L) (f : d.FiniteOps)
    (ha : d.AB L K T D Z) (he : ap K D e) : d.score L K T e := by
  obtain ⟨G,hg,hg'⟩ := h.hitEvent T
  apply scoreOfRow hg'
  apply i.const K h.prior.1 G hg e (apTyped h.prior.1.1.1 he).2
  refine (agreeMass h f ha he).mono ?_
  intro x hx hh
  have eq : ap G x = d.hit T x := funext fun y =>
    propext ((hg' x y).trans (and_iff_right hx))
  rw [eq]
  exact hh

theorem gapBound (h : d.Inputs K) (a : d.SquareAnalysis L)
    (i : d.Integration L) (n : d.Numeric)
    (lr : d.largest K R) (hm : ap R d.Y m) (he : d.plus m e d.I)
    (hh : d.event H) {v : M} (hv : d.gap L K H v) : le v e := by
  obtain ⟨x,y,hx,hy,hxy⟩ := hv
  obtain ⟨u,hu⟩ := i.rows R lr.1.1 H hh
  obtain ⟨w,hw⟩ := i.cols R lr.1.1 H hh
  obtain rfl := h.commute a lr.1 hh hu hw
  exact n.box _ _ _ _ _
    (i.rowInterval _ _ lr.1.1 h.prior lr.2.1 m e hm he H hh u x hu hx)
    (i.colInterval _ _ lr.1.1 h.prior lr.2.1 m e hm he H hh u y hw hy) hxy

theorem eventOfScore (h : d.Inputs K) (i : d.Integration L) (n : d.Numeric)
    (ht : d.test L T) (hs : d.score L K T e) :
    ∃ H, d.event H ∧ d.gap L K H e := by
  obtain ⟨G,hg,he,hr⟩ := h.eventIntegral L T K e hs
  exact ⟨G,hg,e,d.O,hr,i.colZero K h.prior.1 G hg (nullColumns h i ht he),
    .inr (n.addZero _ (integralNum hs))⟩

end IU841.Data
