module
public import SKMatched

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {S T : Finset (Fin n)}
theorem pos_diff {α : Type} {ts : List α} {f g : α → ℂ} {d : α → ℝ}
    (h : ∀ a ∈ ts, ‖f a - g a‖ ≤ d a) :
    ‖positions ts f - positions ts g‖ ≤ positions ts d := by
  induction ts with
  | nil => simp [positions]
  | cons a ts ih =>
    rw [pos_cons,pos_cons,pos_cons,add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (h _ List.mem_cons_self)
      (ih fun x m => h _ (List.mem_cons_of_mem _ m)))

variable {Γ β : ℝ} {R : Finset (Fin n)}
def swapGap (Γ β : ℝ) (u : Word S) (a : Word T) (b : Word R) (v : Word S) :=
  averaged Γ β (fourProd Γ u a b v) - averaged Γ β (fourProd Γ u b a v)

theorem finite_exchange (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (u : Word S) (a : Word T) (b : Word R) (v : Word S)
    (ht : T ⊆ S) (hr : R ⊆ S) (hd : Disjoint T R) :
    ‖swapGap Γ β u a b v‖ ≤
      2 * errorK Γ β S.card (u.order+(a.order+b.order)+v.order) / n := by
  obtain ⟨c,m⟩ := assemble_four hn hg hb u a b v ht hr
  have p := (assemble_four hn hg hb u b a v hr ht).2
  let k := u.order + (a.order+b.order) + v.order
  let D := 2 * lossK Γ β k / n
  have d : 0 ≤ D := div_nonneg (mul_nonneg (by norm_num) (loss_nn ..)) (Nat.cast_nonneg _)
  have q := mul_le_mul_of_nonneg_left (costed_total c) d
  have l : D * allRate S.card k = 2 * errorK Γ β S.card k / n := by
    rw [errorK];unfold D;ring
  rw [swapGap,m,p]
  refine le_trans ?_ (q.trans_eq l)
  rw [← pos_left,pos_four,pos_four,pos_four]
  apply pos_diff
  intro x hx
  rw [pos_comm (historiesOf b) (historiesOf a)]
  apply pos_diff
  intro y hy
  apply pos_diff
  intro z hz
  apply pos_diff
  intro w hw
  exact matched_term hn hg hb ht hr hd (verify_history u x hx)
    (verify_history a y hy) (verify_history b z hz) (verify_history v w hw)

theorem exchange_at (hn : 0 < n) (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (u : Word S) (a : Word T) (b : Word R) (v : Word S)
    (ht : T ⊆ S) (hr : R ⊆ S) (hd : Disjoint T R) {q : ℕ} (hq : S.card ≤ q) :
    ‖swapGap Γ β u a b v‖ ≤
      2 * errorK Γ β q (u.order+(a.order+b.order)+v.order) / n :=
  (finite_exchange hn hg hb u a b v ht hr hd).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (error_mono Γ β _ hq) (by norm_num)) (Nat.cast_nonneg n))

theorem microscopic_swap (hg : 0 ≤ Γ) (hb : 0 ≤ β)
    (s t r : ∀ n, Finset (Fin n)) (u : ∀ n, Word (s n)) (a : ∀ n, Word (t n))
    (b : ∀ n, Word (r n)) (v : ∀ n, Word (s n)) (q k : ℕ)
    (sites : ∀ᶠ n in atTop, (s n).card ≤ q ∧ t n ⊆ s n ∧ r n ⊆ s n ∧ Disjoint (t n) (r n))
    (orders : ∀ᶠ n in atTop, (u n).order+((a n).order+(b n).order)+(v n).order=k) :
    Tendsto (fun n => swapGap Γ β (u n) (a n) (b n) (v n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 2 * errorK Γ β q k)).div_atTop tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [sites,orders,eventually_gt_atTop 0] with n h z hn
  simpa only [z] using exchange_at hn hg hb (u n) (a n) (b n) (v n) h.2.1 h.2.2.1 h.2.2.2 h.1

-- REPORTS
end SK
end
end
#check SK.pos_diff
#print axioms SK.pos_diff
#check SK.finite_exchange
#print axioms SK.finite_exchange
#check SK.exchange_at
#print axioms SK.exchange_at
#check SK.microscopic_swap
#print axioms SK.microscopic_swap
