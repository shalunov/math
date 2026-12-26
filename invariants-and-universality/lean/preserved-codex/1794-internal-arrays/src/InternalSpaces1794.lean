import InternalPowers1794

/-! The ordinary membership laws in the generic quotient, uniformly
for all internal domains and codomains. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

variable {a b f x y : Name B}

def PairClosed (M : Hull.{u}) (B : Type u) [CompleteBooleanAlgebra B] :=
  ∀ x : Name B, Own M x → ∀ y : Name B, Own M y → Own M (pair x y)

theorem pair_eq {z w : Name B} :
    Same G (pair x y) (pair z w) ↔ Same G x z ∧ Same G y w := by
  unfold Same
  rw [canonicalPair_beq_eq,G.inf]

def ordered (c : PairClosed M B) (x y : World G) : World G :=
  Quotient.liftOn₂ x y (fun a b => value G _ (c _ a.property _ b.property))
    fun _ _ _ _ h k => value_eq.mpr (pair_eq.mpr ⟨h,k⟩)

theorem ordered_mk (c : PairClosed M B) (hx : Own M x) (hy : Own M y) :
    ordered c (value G x hx) (value G y hy) = value G _ (c _ hx _ hy) := rfl

def Edge (c : PairClosed M B) (f x y : World G) := Belongs (ordered c x y) f
def PowerOf (a p : World G) := ∀ x : World G, Belongs x p ↔
  ∀ z : World G, Belongs z x → Belongs z a
def ProductOf (c : PairClosed M B) (a b p : World G) := ∀ z : World G, Belongs z p ↔
  ∃ x y : World G, Belongs x a ∧ Belongs y b ∧ z = ordered c x y
def FunctionOn (c : PairClosed M B) (a b f : World G) : Prop :=
  (∀ z : World G, Belongs z f → ∃ x y : World G, Belongs x a ∧ Belongs y b ∧
    z = ordered c x y) ∧
  ∀ x : World G, Belongs x a →
    (∃ y : World G, Belongs y b ∧ Edge c f x y) ∧
    ∀ y z : World G, Edge c f x y → Edge c f x z → y = z
def SpaceOf (c : PairClosed M B) (a b p : World G) :=
  ∀ f : World G, Belongs f p ↔ FunctionOn c a b f

structure Laws (G : Generic M B) : Prop where
  pairs : PairClosed M B
  pow : ∀ a : Name B, Own M a → Own M (powers a) ∧
    ∀ f : Name B, Own M f → (In G f (powers a) ↔ SubsetIn G f a)
  prod : ∀ a : Name B, Own M a → ∀ b : Name B, Own M b →
    Own M (product a b) ∧ ∀ z : Name B, Own M z → (In G z (product a b) ↔
      ∃ x : Name B, Own M x ∧ ∃ y : Name B, Own M y ∧
        (In G x a ∧ In G y b) ∧ Same G z (pair x y))
  funs : ∀ a : Name B, Own M a → ∀ b : Name B, Own M b →
    Own M (space a b) ∧ ∀ f : Name B, Own M f →
      Own M (restrictGraph a b f) ∧ (In G f (space a b) ↔
        SubsetIn G f (product a b) ∧ Maps G a b f)

theorem truth_product (a b z : Name B) :
    Truth (mem z (product a b)) (fun M G =>
      ∃ x : Name B, Own M x ∧ ∃ y : Name B, Own M y ∧
        (In G x a ∧ In G y b) ∧ Same G z (pair x y)) := by
  rw [mem_product]
  exact Truth.some fun x => Truth.some fun y =>
    ((Truth.atom (mem x a)).and (Truth.atom (mem y b))).and (Truth.atom (beq z (pair x y)))

theorem laws : ∀ᶠ M in club, ∀ G : Generic M B, Laws G := by
  have hp := diagonal fun a : Name B => diagonal fun b : Name B => own (pair a b)
  have hpow := diagonal fun a : Name B => (own (powers a)).and
    (diagonal fun f : Name B => show ∀ᶠ M in club, ∀ G : Generic M B,
      In G f (powers a) ↔ SubsetIn G f a by
        unfold In; rw [mem_powers]; exact truth_subset _ _)
  have hprod := diagonal fun a : Name B => diagonal fun b : Name B =>
    (own (product a b)).and (diagonal fun z => truth_product a b z)
  have hf := diagonal fun a : Name B => diagonal fun b : Name B =>
    (own (space a b)).and (diagonal fun f => (own (restrictGraph a b f)).and (truth_space a b f))
  filter_upwards [hp,hpow,hprod,hf] with M cp cpow cprod cf G
  exact ⟨cp,fun a ha => ⟨(cpow a ha).1,fun f h => (cpow a ha).2 f h G⟩,
    fun a ha b hb => ⟨(cprod a ha b hb).1,fun z h => (cprod a ha b hb).2 z h G⟩,
    fun a ha b hb => ⟨(cf a ha b hb).1,fun f h =>
      ⟨((cf a ha b hb).2 f h).1,((cf a ha b hb).2 f h).2 G⟩⟩⟩

theorem Laws.powerOf (l : Laws G) (ha : Own M a) :
    PowerOf (value G _ ha) (value G _ (l.pow _ ha).1) := by
  intro x
  refine Quotient.inductionOn x ?_
  rintro ⟨f,hf⟩
  exact ((l.pow _ ha).2 _ hf).trans
    ⟨fun h z => Quotient.inductionOn z fun w => h _ w.property,
      fun h z hz => h (value G z hz)⟩

theorem Laws.productOf (l : Laws G) (ha : Own M a) (hb : Own M b) :
    ProductOf l.pairs (value G _ ha) (value G _ hb) (value G _ (l.prod _ ha _ hb).1) := by
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨w,hw⟩
  refine ((l.prod _ ha _ hb).2 _ hw).trans ⟨?_,?_⟩
  · rintro ⟨x,hx,y,hy,⟨h,k⟩,he⟩
    exact ⟨value G _ hx,value G _ hy,h,k,value_eq.mpr he⟩
  · rintro ⟨x,y,h,k,he⟩
    induction x using Quotient.inductionOn with
    | _ r =>
      induction y using Quotient.inductionOn with
      | _ s => exact ⟨_,r.property,_,s.property,⟨h,k⟩,value_eq.mp he⟩

theorem Laws.spaceOf (l : Laws G) (ha : Own M a) (hb : Own M b) :
    SpaceOf l.pairs (value G _ ha) (value G _ hb) (value G _ (l.funs _ ha _ hb).1) := by
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨f,hf⟩
  refine (((l.funs _ ha _ hb).2 _ hf).2).trans ⟨?_,?_⟩
  · rintro ⟨hs,ht⟩
    refine ⟨fun w => Quotient.inductionOn w fun r h =>
      (l.productOf ha hb _).mp (hs _ r.property h),fun w => Quotient.inductionOn w ?_⟩
    rintro ⟨x,hx⟩ h
    obtain ⟨⟨y,hy,hb',he⟩,hu⟩ := ht _ hx h
    refine ⟨⟨value G _ hy,hb',he⟩,fun i j => Quotient.inductionOn₂ i j ?_⟩
    exact fun i j hi hj => value_eq.mpr (hu _ i.property _ j.property ⟨hi,hj⟩)
  · rintro ⟨hs,ht⟩
    refine ⟨fun x hx h => (l.productOf ha hb _).mpr (hs (value G _ hx) h),
      fun x hx h => ?_⟩
    obtain ⟨⟨y,hy,he⟩,hu⟩ := ht (value G _ hx) h
    refine ⟨?_,fun i hi j hj e => value_eq.mp
      (hu (value G _ hi) (value G _ hj) e.1 e.2)⟩
    induction y using Quotient.inductionOn with
    | _ r => exact ⟨_,r.property,hy,he⟩

theorem Laws.full (l : Laws G) (a b : World G) :
    ∃ p q r : World G, ProductOf l.pairs a b p ∧ PowerOf p q ∧ SpaceOf l.pairs a b r ∧
      ∀ f : World G, Belongs f r → Belongs f q := by
  refine Quotient.inductionOn₂ a b ?_
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  have hp := l.productOf hx hy
  have hq := l.powerOf (l.prod _ hx _ hy).1
  have hr := l.spaceOf hx hy
  exact ⟨_,_,_,hp,hq,hr,fun f hf => (hq f).mpr fun z hz =>
    (hp z).mpr (((hr f).mp hf).1 _ hz)⟩

theorem pair_product : In G (pair x y) (product a b) ↔ In G x a ∧ In G y b := by
  unfold In; rw [pair_mem_product,G.inf]

theorem restricted : In G x (restrictGraph a b f) ↔ In G x (product a b) ∧ In G x f := by
  unfold In; rw [mem_restrict,G.inf]

theorem Laws.restrict (l : Laws G) (ha : Own M a) (hb : Own M b) (hf : Own M f)
    (h : Maps G a b f) : In G (restrictGraph a b f) (space a b) := by
  have hr := ((l.funs _ ha _ hb).2 _ hf).1
  apply (((l.funs _ ha _ hb).2 _ hr).2).mpr
  refine ⟨fun _ _ hx => (restricted.mp hx).1,fun x hx e => ?_⟩
  obtain ⟨⟨y,hy,k,he⟩,hu⟩ := h _ hx e
  exact ⟨⟨_,hy,k,restricted.mpr ⟨pair_product.mpr ⟨e,k⟩,he⟩⟩,fun i hi j hj p =>
    hu _ hi _ hj ⟨(restricted.mp p.1).2,(restricted.mp p.2).2⟩⟩

end IU1794.Extension.Internal
end
