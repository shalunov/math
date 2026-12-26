import ICHahn
namespace IU842
universe u
variable {V : Type u} [S : L.Structure V] {z w a b c d x y : V}

variable {i j k m n f g p q u v t s r A B C X Y L K M R : V}

def portion (z w d a b : V) := cut z w b ∧ ∀ i j, rat z w i j →
  (G b i j ↔ ∃ k, nprod w d i k ∧ G a k j)
noncomputable section
namespace Q
variable {h : ZF z w} {d : NN h}
def timesN (d : NN h) (p : Q h) : Q h := ⟨d*p.n,p.d,p.pos⟩
def overN (p : Q h) (pos : 0 < d) : Q h := ⟨p.n,d*p.d,mul_pos pos p.pos⟩
theorem timesLt (pos : 0 < d) (p q : Q h) : p.timesN d < q.timesN d ↔ p < q := by
  change d*p.n*q.d < d*q.n*p.d ↔ p.n*q.d < q.n*p.d
  rw [mul_assoc,mul_assoc,mul_lt_mul_iff_right₀ pos]
theorem timesOver (pos : 0 < d) (p q : Q h) :
    p.timesN d < q ↔ p < q.overN pos := by
  change d*p.n*q.d < q.n*p.d ↔ p.n*(d*q.d) < q.n*p.d
  rw [mul_comm d p.n,mul_assoc]
theorem restoreLe (pos : 0 < d) (p : Q h) : (p.overN pos).timesN d ≤ p := by
  change d*p.n*p.d ≤ p.n*(d*p.d)
  rw [mul_comm d p.n,mul_assoc]
theorem timesSum (d : NN h) (p q : Q h) :
    (p+q).timesN d = p.timesN d + q.timesN d := by
  change Q.mk (d*(p.n*q.d+q.n*p.d)) (p.d*q.d) _ =
    Q.mk (d*p.n*q.d+d*q.n*p.d) (p.d*q.d) _
  rw [mul_add,mul_assoc,mul_assoc d q.n]
theorem overSum (pos : 0 < d) (p q : Q h) :
    (p+q).overN pos ≤ p.overN pos + q.overN pos := by
  change (p.n*q.d+q.n*p.d)*(d*p.d*(d*q.d)) ≤
    (p.n*(d*q.d)+q.n*(d*p.d))*(d*(p.d*q.d))
  rw [add_mul,add_mul]
  exact le_of_eq (by congr 1 <;> ac_rfl)
end Q

namespace Mass
variable {h : ZF z w} {d : NN h}
theorem existsDiv (a : Mass h) (pos : 0 < d) :
    ∃ b : Mass h, ∀ p : Q h, p.below b.val ↔ (p.timesN d).below a.val := by
  have : Nonempty V := ⟨z⟩
  obtain ⟨r,cr,pr⟩ := h.makeCut (fun i j => ∃ k, nprod w d.val i k ∧ G a.val k j)
    (by fm) (fun p => (p.timesN d).below a.val) (by
      intro p
      exact ⟨fun ⟨k,prod,g⟩ => by rw [h.prodUnique prod (NN.mul d p.n)] at g; exact g,
        fun t => ⟨_,NN.mul d p.n,t⟩⟩) (by
      obtain ⟨p,b⟩ := h.bound a.ok
      refine ⟨p,fun t => b (h.lowerQ a.ok t ?_)⟩
      change p.n*p.d ≤ d*p.n*p.d
      rw [← one_mul (p.n*p.d),mul_assoc d]
      exact mul_le_mul_of_nonneg_right (show (1 : NN h) ≤ d from NN.nextLe pos)
        (NN.nonneg _)) (fun p q tq lt => h.downQ a.ok tq ((Q.timesLt pos p q).mpr lt)) (by
      intro p pt
      obtain ⟨q,tq,lt⟩ := h.upQ a.ok pt
      exact ⟨q.overN pos,h.lowerQ a.ok tq (q.restoreLe pos),(Q.timesOver pos p q).mp lt⟩)
  exact ⟨⟨r,cr⟩,pr⟩

def divN (a : Mass h) (pos : 0 < d) := (existsDiv a pos).choose
theorem readDiv (a : Mass h) (pos : 0 < d) (p : Q h) :
    p.below (a.divN pos).val ↔ (p.timesN d).below a.val :=
  (existsDiv a pos).choose_spec p
theorem portionIff (a : Mass h) (pos : 0 < d) :
    portion z w d.val a.val b ↔ b = (a.divN pos).val := by
  have test (i j : V) (ij : rat z w i j) :
      G (a.divN pos).val i j ↔ ∃ k, nprod w d.val i k ∧ G a.val k j := by
    let p := Q.ofRat h ij
    exact (readDiv a pos p).trans ⟨fun t => ⟨_,NN.mul d p.n,t⟩,
      fun ⟨k,u,t⟩ => by rw [h.prodUnique u (NN.mul d p.n)] at t; exact t⟩
  exact ⟨fun t => h.cutExt t.1 (a.divN pos).ok fun i j ij =>
    (t.2 i j ij).trans (test i j ij).symm, by rintro rfl; exact ⟨(a.divN pos).ok,test⟩⟩

theorem divAdd (a b : Mass h) (pos : 0 < d) :
    (a+b).divN pos = a.divN pos + b.divN pos := by
  apply le_antisymm
  · apply h.compareCuts ((a+b).divN pos).ok (a.divN pos + b.divN pos).ok
    intro r t
    obtain ⟨p,q,pa,qb,lt⟩ := h.budgetSplit a.ok b.ok (sum _ _) _
      ((readDiv _ pos r).mp t)
    have pe (m : Mass h) (p : Q h) (v : permits m.val p) :
        permits (m.divN pos).val (p.overN pos) :=
      v.imp id fun pt => (readDiv _ _ _).mpr (h.lowerQ m.ok pt (p.restoreLe pos))
    exact h.budgetBound (a.divN pos).ok (b.divN pos).ok (sum _ _) (pe a p pa) (pe b q qb)
      (lt_of_lt_of_le ((Q.timesOver pos _ _).mp lt) (Q.overSum pos _ _))
  · apply h.compareCuts (a.divN pos + b.divN pos).ok ((a+b).divN pos).ok
    intro r t
    obtain ⟨p,q,pa,qb,lt⟩ := h.budgetSplit (a.divN pos).ok (b.divN pos).ok (sum _ _) _ t
    have pe (m : Mass h) (p : Q h) (v : permits (m.divN pos).val p) :
        permits m.val (p.timesN d) :=
      v.imp (fun u => by change d*p.n = 0; rw [u,mul_zero]) ((readDiv _ _ _).mp)
    apply (readDiv _ _ _).mpr
    exact h.budgetBound a.ok b.ok (sum _ _) (pe a p pa) (pe b q qb)
      (by rw [← Q.timesSum]; exact (Q.timesLt pos _ _).mpr lt)

theorem divZeroIff (a : Mass h) (pos : 0 < d) :
    a.divN pos = 0 ↔ a = 0 := by
  constructor
  · intro eq
    apply le_antisymm _ (nn _)
    apply h.compareCuts a.ok h.zeroCut
    intro p pa
    have pt := (readDiv a pos (p.overN pos)).mpr (h.lowerQ a.ok pa (p.restoreLe pos))
    rw [eq] at pt
    exact (h.noEmptyEntry _ _ pt).elim
  · rintro rfl
    apply le_antisymm _ (nn _)
    exact h.compareCuts (divN 0 pos).ok h.zeroCut fun p t =>
      (h.noEmptyEntry _ _ ((readDiv 0 pos p).mp t)).elim

theorem divMono {a b : Mass h} (pos : 0 < d) (ab : a ≤ b) :
    a.divN pos ≤ b.divN pos :=
  h.compareCuts (a.divN pos).ok (b.divN pos).ok fun p t => (readDiv b pos p).mpr
    (G.liftSub ab ((readDiv _ _ _).mp t))

theorem divOne (i : NN h) (pos : 0 < i.next) :
    (1 : Mass h).divN pos = i.fee := by
  refine ext (h.cutExt (divN 1 pos).ok i.fee.ok ?_)
  intro a b ab
  let p := Q.ofRat h ab
  refine (readDiv 1 pos p).trans (Iff.trans ?_ (rational p i.unitFee).symm)
  rw [show (p.timesN i.next).below (1 : Mass h).val ↔ (p.timesN i.next).n <
    (p.timesN i.next).d from isOne.2 _ _ (p.timesN i.next).ratOf]
  change i.next*p.n < p.d ↔ p.n*i.next < 1*p.d
  rw [one_mul,mul_comm]
end Mass
end
end IU842
