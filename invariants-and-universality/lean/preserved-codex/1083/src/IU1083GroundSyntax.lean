import IU1083Axioms

/-! Derivability before any forcing or word objects are available. This
language bridge works over Basic alone, so it can be used to obtain
ModelsGround itself. -/
noncomputable section
namespace IU1083.FO
open IU1082 IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
variable {M : Z} {n k : ℕ}

theorem Basic.pair (b : Basic M) {x y : Z} (hx : x ∈ M) (hy : y ∈ M) :
    ZFSet.pair x y ∈ M := b.pairing _ (by simpa using b.pairing _ hx _ hx) _ (b.pairing _ hx _ hy)

def Represented (p : Z → Env n → Prop) :=
  ∃ a : Form n, ∀ M, Basic M → ∀ e, In M e → (sat M a e ↔ p M e)

namespace Represented
variable {p q : Z → Env n → Prop}

theorem change (h : Represented p) (k : ∀ M, Basic M → ∀ e, In M e → (p M e ↔ q M e)) :
    Represented q := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun M b e he => (ha M b e he).trans (k M b e he)⟩

theorem member (i j : Fin n) : Represented (fun _ e => e i ∈ e j) :=
  ⟨.mem i j,fun _ _ _ _ => Iff.rfl⟩
theorem equal (i j : Fin n) : Represented (fun _ e => e i = e j) :=
  ⟨.eq i j,fun _ _ _ _ => Iff.rfl⟩

theorem both (u : Represented p) (v : Represented q) :
    Represented (fun M e => p M e ∧ q M e) := by
  obtain ⟨a,h⟩ := u
  obtain ⟨b,g⟩ := v
  exact ⟨.conj a b,fun M c e he => and_congr (h M c e he) (g M c e he)⟩

theorem no (u : Represented p) : Represented (fun M e => ¬p M e) := by
  obtain ⟨a,h⟩ := u
  exact ⟨.neg a,fun M c e he => not_congr (h M c e he)⟩

theorem arr (u : Represented p) (v : Represented q) :
    Represented (fun M e => p M e → q M e) := (u.both v.no).no.change (by simp)
theorem either (u : Represented p) (v : Represented q) :
    Represented (fun M e => p M e ∨ q M e) := (u.no.arr v).change (by intros; tauto)
theorem equiv (u : Represented p) (v : Represented q) :
    Represented (fun M e => p M e ↔ q M e) :=
  ((u.arr v).both (v.arr u)).change (fun _ _ _ _ => iff_iff_implies_and_implies.symm)

theorem some {p : Z → Env n → Z → Prop}
    (u : Represented (fun M (e : Env (n+1)) => p M (Fin.tail e) (e 0))) :
    Represented (fun M e => ∃ x ∈ M, p M e x) := by
  obtain ⟨a,h⟩ := u
  exact ⟨.ex a,fun M b e he => exists_congr fun x => and_congr_right fun hx => by
    simpa using h M b _ (he.push hx)⟩

theorem every {p : Z → Env n → Z → Prop}
    (u : Represented (fun M (e : Env (n+1)) => p M (Fin.tail e) (e 0))) :
    Represented (fun M e => ∀ x ∈ M, p M e x) :=
  (some (p := fun M e x => ¬ p M e x) u.no).no.change (by simp)

theorem unordered (x y z : Fin n) :
    Represented (fun M e => BaseFormula.Unordered M (e x) (e y) (e z)) := by
  unfold BaseFormula.Unordered
  apply both (member x z)
  apply both (member y z)
  apply every
  exact (member 0 z.succ).arr ((equal 0 x.succ).either (equal 0 y.succ))

theorem ordered (x y z : Fin n) :
    Represented (fun M e => BaseFormula.Ordered M (e x) (e y) (e z)) := by
  unfold BaseFormula.Ordered
  apply some
  apply some
  apply both
  · apply unordered
  apply both <;> apply unordered

theorem pairEq (z x y : Fin n) :
    Represented (fun _ e => e z = pair (e x) (e y)) := by
  refine (ordered x y z).change fun M b e h => ?_
  exact BaseFormula.ordered_iff (Sentences.emptyOrder b.trans (b.trans.mem_trans omega_zero
    b.infinity)) (h z)

abbrev Stack (k : ℕ) := Env k → List Z
def Lookup (v : Stack k) (n : ℕ) := ∀ i < n, ∃ j, ∀ e, (v e).getD i ∅ = e j
def push (v : Stack k) : Stack (k+1) := fun e => e 0 :: v (Fin.tail e)

theorem next_stack {v : Stack k} (h : Lookup v n) : Lookup (push v) (n+1) := by
  rintro (_|i) hi
  · exact ⟨0,fun _ => rfl⟩
  obtain ⟨j,hj⟩ := h i (Nat.lt_of_succ_lt_succ hi)
  exact ⟨j.succ,fun e => hj (Fin.tail e)⟩

theorem term_mem (a : Term) (ha : a.Scoped n) {v : Stack k} (h : Lookup v n)
    (b : Basic M) (e : Env k) (he : In M e) : a.eval (v e) ∈ M := by
  induction a with
  | var i =>
    obtain ⟨j,hj⟩ := h i (of_decide_eq_true ha)
    rw [Term.eval,hj]
    exact he _
  | pair a b' u w =>
    obtain ⟨hu,hw⟩ := Bool.and_eq_true_iff.mp ha
    exact b.pair (u hu) (w hw)

theorem term_eq (a : Term) (ha : a.Scoped n) {v : Stack k} (h : Lookup v n)
    (j : Fin k) : Represented (fun _ e => e j = a.eval (v e)) := by
  induction a generalizing k with
  | var i =>
    obtain ⟨l,hl⟩ := h i (of_decide_eq_true ha)
    simp only [Term.eval,hl]
    exact equal j l
  | pair a b u w =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ha
    have ht : Lookup (fun e : Env (k+2) => v (Fin.tail (Fin.tail e))) n := by
      intro i hi
      obtain ⟨l,hl⟩ := h i hi
      exact ⟨l.succ.succ,fun e => hl _⟩
    have r : Represented (fun M e => ∃ x ∈ M, ∃ y ∈ M, x = a.eval (v e) ∧
        y = b.eval (v e) ∧ e j = pair x y) := by
      apply some
      apply some
      exact (u ha ht 1).both ((w hb ht 0).both (pairEq j.succ.succ 1 0))
    refine r.change fun M B e he => ?_
    exact ⟨fun ⟨_,_,_,_,rfl,rfl,k⟩ => k,fun k =>
      ⟨_,term_mem a ha h B e he,_,term_mem b hb h B e he,rfl,rfl,k⟩⟩

theorem tail_lookup {v : Stack k} (h : Lookup v n) :
    Lookup (fun e : Env (k+1) => v (Fin.tail e)) n := by
  intro i hi
  obtain ⟨j,hj⟩ := h i hi
  exact ⟨j.succ,fun e => hj _⟩

theorem formula (a : Formula) (ha : a.Scoped n) {v : Stack k} (h : Lookup v n) :
    Represented (fun M e => a.eval M (v e)) := by
  induction a generalizing n k with
  | eq a b | mem a b =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ha
    have r := (term_eq a ha (tail_lookup (tail_lookup h)) 1).both
      (term_eq b hb (tail_lookup (tail_lookup h)) 0)
    first
    | suffices t : Represented (fun M e => ∃ x ∈ M, ∃ y ∈ M,
          (x = a.eval (v e) ∧ y = b.eval (v e)) ∧ x = y) from
        t.change (fun M B e he => ⟨fun ⟨_,_,_,_,⟨rfl,rfl⟩,k⟩ => k,fun k =>
          ⟨_,term_mem a ha h B e he,_,term_mem b hb h B e he,⟨rfl,rfl⟩,k⟩⟩)
      apply some
      apply some
      exact r.both (equal 1 0)
    | suffices t : Represented (fun M e => ∃ x ∈ M, ∃ y ∈ M,
          (x = a.eval (v e) ∧ y = b.eval (v e)) ∧ x ∈ y) from
        t.change (fun M B e he => ⟨fun ⟨_,_,_,_,⟨rfl,rfl⟩,k⟩ => k,fun k =>
          ⟨_,term_mem a ha h B e he,_,term_mem b hb h B e he,⟨rfl,rfl⟩,k⟩⟩)
      apply some
      apply some
      exact r.both (member 1 0)
  | conj a b u w | disj a b u w | imp a b u w | iff a b u w =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ha
    first
    | exact (u ha h).both (w hb h)
    | exact (u ha h).either (w hb h)
    | exact (u ha h).arr (w hb h)
    | exact (u ha h).equiv (w hb h)
  | neg a u => exact (u ha h).no
  | ex a u =>
    simp only [Formula.eval]
    apply some
    exact u ha (next_stack h)
  | all a u =>
    simp only [Formula.eval]
    apply every
    exact u ha (next_stack h)
  | ball t a u | bex t a u =>
    obtain ⟨ht,ha⟩ := Bool.and_eq_true_iff.mp ha
    have mem : Represented (fun _ (e : Env (k+1)) => e 0 ∈ t.eval (v (Fin.tail e))) := by
      have r : Represented (fun M (e : Env (k+1)) => ∃ z ∈ M,
          z = t.eval (v (Fin.tail e)) ∧ e 0 ∈ z) := by
        apply some
        exact (term_eq t ht (tail_lookup (tail_lookup h)) 0).both (member 1 0)
      refine r.change fun M b e he => ?_
      exact ⟨fun ⟨_,_,rfl,k⟩ => k,fun k => ⟨_,term_mem t ht h b _ (fun i => he i.succ),rfl,k⟩⟩
    have inner := u ha (next_stack h)
    first
    | have r : Represented (fun M e => ∀ x ∈ M, x ∈ t.eval (v e) → a.eval M (x :: v e)) := by
        apply every
        exact mem.arr inner
      exact r.change fun M b e he =>
        ⟨fun r x hx => r x (b.trans.mem_trans hx (term_mem t ht h b e he)) hx,fun r x _ => r x⟩
    | have r : Represented (fun M e => ∃ x ∈ M, x ∈ t.eval (v e) ∧ a.eval M (x :: v e)) := by
        apply some
        exact mem.both inner
      exact r.change fun M b e he => ⟨fun ⟨x,_,hx,k⟩ => ⟨x,hx,k⟩,
        fun ⟨x,hx,k⟩ => ⟨x,b.trans.mem_trans hx (term_mem t ht h b e he),hx,k⟩⟩

end Represented
end IU1083.FO
