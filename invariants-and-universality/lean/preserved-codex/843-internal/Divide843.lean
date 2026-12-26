import Remainder843
open IU842
noncomputable section
namespace IU843FO
universe u
set_option maxHeartbeats 1500000
variable {V : Type u} [S : L.Structure V] {z w : V} {h : ZF z w}
variable {i j k l : NN h}

theorem divide_one (x : Mass h) : x.divN (show (0 : NN h) < 1 from zero_lt_one) = x := by
  apply Mass.ext
  apply h.cutExt (Mass.divN _ _).ok x.ok
  intro a b ab
  let p := Q.ofRat h ab
  refine (x.readDiv _ p).trans ?_
  have e : p.timesN 1 = p := by unfold Q.timesN; rw [one_mul]
  rw [e]; rfl

theorem divide_twice (x : Mass h) (hi : 0 < i) (hj : 0 < j) :
    (x.divN hi).divN hj = x.divN (mul_pos hi hj) := by
  apply Mass.ext
  apply h.cutExt (Mass.divN _ _).ok (Mass.divN _ _).ok
  intro a b ab
  let p := Q.ofRat h ab
  refine ((x.divN hi).readDiv hj p).trans ((x.readDiv hi _).trans ?_)
  refine Iff.trans ?_ (x.readDiv (mul_pos hi hj) p).symm
  change (Q.timesN i (Q.timesN j p)).below x.val ↔ (p.timesN (i*j)).below x.val
  unfold Q.timesN
  rw [mul_assoc]

theorem divide_order {x y : Mass h} (hi : 0 < i) :
    x.divN hi ≤ y.divN hi ↔ x ≤ y := by
  refine ⟨fun e => h.compareCuts x.ok y.ok ?_,Mass.divMono hi⟩
  intro p px
  have z := (x.readDiv hi (p.overN hi)).mpr (h.lowerQ x.ok px (p.restoreLe hi))
  have u := (y.readDiv hi (p.overN hi)).mp (G.liftSub e z)
  exact h.lowerQ y.ok u (by
    change p.n*(i*p.d) ≤ i*p.n*p.d
    rw [mul_comm i p.n,mul_assoc])

theorem divide_anti (x : Mass h) (hi : 0 < i) (hj : 0 < j) (ij : i ≤ j) :
    x.divN hj ≤ x.divN hi := by
  apply h.compareCuts (Mass.divN _ _).ok (Mass.divN _ _).ok
  intro p px
  apply (x.readDiv hi p).mpr
  exact h.lowerQ x.ok ((x.readDiv hj p).mp px) (by
    change i*p.n*p.d ≤ j*p.n*p.d
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ij (NN.nonneg _)) p.pos.le)

theorem times_add (p : Q h) (i j : NN h) :
    p.timesN (i+j) ≤ p.timesN i + p.timesN j ∧ p.timesN i + p.timesN j ≤ p.timesN (i+j) := by
  change (i+j)*p.n*(p.d*p.d) ≤ (i*p.n*p.d+j*p.n*p.d)*p.d ∧
    (i*p.n*p.d+j*p.n*p.d)*p.d ≤ (i+j)*p.n*(p.d*p.d)
  rw [add_mul i j p.n,← add_mul (i*p.n) (j*p.n) p.d,mul_assoc (i*p.n+j*p.n) p.d p.d]
  exact ⟨le_rfl,le_rfl⟩

theorem divide_join {x y a : Mass h} (hi : 0 < i) (hj : 0 < j)
    (hx : x.divN hi = a) (hy : y.divN hj = a) :
    (x + y).divN (add_pos hi hj) = a := by
  apply Mass.ext
  apply h.cutExt (Mass.divN _ _).ok a.ok
  intro b c bc
  let p := Q.ofRat h bc
  refine ((x+y).readDiv (add_pos hi hj) p).trans ?_
  change (p.timesN (i+j)).below (x+y).val ↔ p.below a.val
  have rx := x.readDiv hi p
  have ry := y.readDiv hj p
  rw [hx] at rx
  rw [hy] at ry
  constructor
  · intro v
    by_contra no
    obtain ⟨u,w,hu,hw,lt⟩ := h.budgetSplit x.ok y.ok (Mass.sum x y) _ v
    have bound (m : Mass h) (q r : Q h) (hq : permits m.val q) (hr : ¬r.below m.val) : q ≤ r :=
      hq.elim (fun e => (Q.leZero e).trans (Q.nonneg r))
        (fun e => Q.le_of_not_lt (fun g => hr (h.downQ m.ok e g)))
    exact lt.not_ge ((Q.plusLe (bound x _ _ hu (mt rx.mpr no))
      (bound y _ _ hw (mt ry.mpr no))).trans (times_add p i j).2)
  · intro v
    obtain ⟨q,hq,lt⟩ := h.upQ x.ok (rx.mp v)
    exact h.budgetBound x.ok y.ok (Mass.sum x y) (.inr hq) (.inr (ry.mp v))
      (lt_of_le_of_lt (times_add p i j).1 (Q.plusLt lt le_rfl))

theorem rescale_le {x y t : Mass h} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l)
    (hx : x.divN hi = t.divN hj) (hy : y.divN hk = t.divN hl) (r : l*i ≤ j*k) : x ≤ y := by
  have p := congrArg (fun a : Mass h => a.divN hk) hx
  have q := congrArg (fun a : Mass h => a.divN hi) hy
  rw [divide_twice,divide_twice] at p q
  apply (divide_order (mul_pos hi hk)).mp
  rw [p,show y.divN (mul_pos hi hk) = y.divN (mul_pos hk hi) from by
    congr 1; exact mul_comm i k,q]
  exact divide_anti t _ _ r
end IU843FO
