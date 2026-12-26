import ICLift

/-! Finite values. Arithmetic witnesses are internal, and valuation
equalities are used only on the domain of a verified function. -/
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

noncomputable section
structure Mass {z w : V} (h : ZF z w) where
  val : V
  ok : cut z w val

namespace Mass
variable {h : ZF z w}
theorem ext {a b : Mass h} (e : a.val = b.val) : a = b := by
  cases a; cases b; congr

instance : LinearOrder (Mass h) where
  le a b := sub a.val b.val
  le_refl _ := .refl _
  le_trans _ _ _ := sub.trans
  le_antisymm _ _ ab ba := ext (h.antisymm ab ba)
  le_total a b := h.totalCuts a.ok b.ok
  toDecidableLE := Classical.decRel _

instance : Zero (Mass h) := ⟨⟨z,h.zeroCut⟩⟩
instance : One (Mass h) := ⟨⟨h.oneExists.choose,h.oneExists.choose_spec.1⟩⟩
instance : Add (Mass h) := ⟨fun a b =>
  ⟨(h.plusExists a.ok b.ok).choose,(h.plusExists a.ok b.ok).choose_spec.1.1⟩⟩

theorem sum (a b : Mass h) : plus z w a.val b.val (a+b).val :=
  (h.plusExists a.ok b.ok).choose_spec.1

instance : AddCommMonoid (Mass h) where
  add_comm a b := ext (h.plusUnique (h.cashComm a.ok b.ok (sum a b)) (sum b a))
  add_assoc a b c := ext (h.cashAssoc a.ok b.ok c.ok (sum a b) (sum b c)
    (sum (a+b) c) (sum a (b+c)))
  add_zero a := ext (h.zeroRight (sum a 0) a.ok)
  zero_add a := ext (h.zeroLeft (sum 0 a) a.ok)
  nsmul := nsmulRec

instance : IsOrderedCancelAddMonoid (Mass h) where
  add_le_add_left a b ab c := h.cutMonotone a.ok c.ok b.ok c.ok
    (sum a c) (sum b c) ab (.refl _)
  le_of_add_le_add_left a b c bc := by
    rw [add_comm a b,add_comm a c] at bc
    exact h.cashCancel b.ok c.ok a.ok (sum b a) (sum c a) bc

theorem nn (a : Mass h) : 0 ≤ a := fun _ x => (h.empty _ x).elim
theorem zeroVal : (0 : Mass h).val = z := rfl
theorem isOne : one z w (1 : Mass h).val := h.oneExists.choose_spec

def real (p : Q h) : Mass h := ⟨(h.rationalCut p).choose,(h.rationalCut p).choose_spec.1⟩
theorem rational (p q : Q h) : p.below (real q).val ↔ p < q :=
  (h.rationalCut q).choose_spec.2 p

theorem realLe {p q : Q h} (pq : p ≤ q) : real p ≤ real q :=
  h.compareCuts (real p).ok (real q).ok fun _ pt =>
    (rational _ _).mpr (lt_of_lt_of_le ((rational _ _).mp pt) pq)

theorem realLt {p q : Q h} (pq : p < q) : real p < real q := by
  apply lt_of_le_of_ne (realLe pq.le)
  intro eq
  have a := (rational _ _).mpr pq
  rw [← eq] at a
  exact lt_irrefl _ ((rational _ _).mp a)

theorem realZero : real (0 : Q h) = 0 := by
  apply ext
  exact h.cutExt (real 0).ok h.zeroCut fun a b ab =>
    iff_of_false (fun x => ((rational (Q.ofRat h ab) 0).mp x).not_ge (Q.nonneg _))
      (h.noEmptyEntry _ _)

theorem read_lt (p : Q h) (a : Mass h) : p.below a.val ↔ real p < a := by
  constructor
  · intro pa
    have le : real p ≤ a := h.compareCuts (real p).ok a.ok
      (fun q t => h.downQ a.ok pa ((rational _ _).mp t))
    exact lt_of_le_of_ne le (fun eq => by
      rw [← eq] at pa; exact lt_irrefl p ((rational _ _).mp pa))
  · intro lt
    by_contra no
    exact lt.not_ge (h.compareCuts a.ok (real p).ok fun q qa =>
      (rational _ _).mpr ((Q.compareOr _ _).resolve_right fun v => no (h.lowerQ a.ok qa v)))

theorem gap {a b : Mass h} (lt : a < b) :
    ∃ p : Q h, 0 < p ∧ a + real p ≤ b := by
  have ex : ∃ p : Q h, p.below b.val ∧ ¬p.below a.val := by
    by_contra no
    exact lt.not_ge (h.compareCuts b.ok a.ok fun p pb => by
      by_contra na; exact no ⟨p,pb,na⟩)
  obtain ⟨p,pb,na⟩ := ex
  obtain ⟨d,pd,l⟩ := h.cushion b.ok pb
  refine ⟨d,pd,h.compareCuts (a + real d).ok b.ok ?_⟩
  intro t tx
  obtain ⟨i,j,ia,jd,lt'⟩ := h.budgetSplit a.ok (real d).ok (sum _ _) _ tx
  have ip : i ≤ p := ia.elim (fun v => (Q.leZero v).trans (Q.nonneg p))
    (fun v => Q.le_of_not_lt fun w => na (h.downQ a.ok v w))
  have jle : j ≤ d := jd.elim (fun v => (Q.leZero v).trans (Q.nonneg d))
    (fun v => ((rational _ _).mp v).le)
  exact h.downQ b.ok l (lt_of_lt_of_le lt' (Q.plusLe ip jle))

end Mass

def mass (h : ZF z w) (m a : V) : Mass h :=
  open Classical in
  if u : ∃ x : Mass h, G m a x.val then u.choose else 0

namespace ZF
variable (h : ZF z w) {m n X Y : V} {D : V → Prop}
include h

theorem atMass (lm : law z w D m) (da : D a) : G m a (mass h m a).val := by
  obtain ⟨v,mv⟩ := lm.1.val da
  have u : ∃ x : Mass h, G m a x.val := ⟨⟨v,(lm.1.typed mv).2⟩,mv⟩
  unfold mass
  rw [dite_eq_left u]
  exact u.choose_spec

theorem valMass (lm : law z w D m) (ma : G m a x) : (mass h m a).val = x :=
  lm.1.unique (h.atMass lm (lm.1.typed ma).1) ma (lm.1.typed ma).1

theorem massZero (lm : law z w D m) : mass h m z = 0 :=
  Mass.ext (h.valMass lm lm.2.1)

theorem massOne (pm : prob z w D X m) : mass h m X = 1 := by
  obtain ⟨lm,u,ou,mx⟩ := pm
  apply Mass.ext
  rw [h.valMass lm mx]
  exact h.cutExt ou.1 (Mass.isOne (h := h)).1 fun i j ij =>
    (ou.2 _ _ ij).trans ((Mass.isOne (h := h)).2 _ _ ij).symm

theorem massMono (lm : law z w (allY X) m) (ab : sub a b) (bx : sub b X) :
    mass h m a ≤ mass h m b :=
  h.lawMono (h.fullField X) lm (h.atMass lm (ab.trans bx)) (h.atMass lm bx) ab

theorem massSplit (lm : law z w (allY X) m) (ax : sub a X) (bx : sub b X)
    (cx : sub c X) (dj : ∀ t, e t a → ¬ e t b) (un : ∀ t, e t c ↔ e t a ∨ e t b) :
    mass h m a + mass h m b = mass h m c :=
  Mass.ext (h.plusUnique (Mass.sum _ _) (lm.2.2.1 _ _ _ _ _ _
    (h.atMass lm ax) (h.atMass lm bx) (h.atMass lm cx) dj un))

theorem massLe (lm : law z w (allY X) m) (ln : law z w (allY X) n) :
    leM m n ↔ ∀ a, sub a X → mass h m a ≤ mass h n a :=
  ⟨fun e _ ax => e _ _ _ (h.atMass lm ax) (h.atMass ln ax),
    fun l a x y ax ay => by
      rw [← h.valMass lm ax,← h.valMass ln ay]
      exact l a (lm.1.typed ax).1⟩
end ZF
end
end IU842
