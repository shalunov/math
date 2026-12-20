module
public import ProperTransfer


/-! Clock -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

/-- A stationary expectation, its projection to constants, the clock operator,
and a class of uncentered blocks. Only the latter class carries order bounds. -/
structure Clock (R : Type*) [Ring R] [Algebra ℝ R] where
  φ : R →ₗ[ℝ] ℝ
  D : R
  T : R
  ok : R → Prop
  split : ∀ B C, φ (B*D*C) = φ B * φ C
  norm : φ 1 = 1
  unit : ok 1
  join : ∀ {a b}, ok a → ok b → ok (a*T*b)
  drop : ∀ {a b}, ok a → ok b → φ (a*T*b) ≤ φ b
  nn : ∀ {a}, ok a → 0 ≤ φ a
  small : ∀ {a}, ok a → φ a ≤ 1

variable {R : Type*} [Ring R] [Algebra ℝ R] (p : Clock R)

def front (L : R) (A : ℕ → R) (n : ℕ) : R :=
  Nat.rec (A 0) (fun j X => X * L * A (j+1)) n

def tailWord (A : ℕ → R) (i j : ℕ) : R :=
  Nat.rec (motive := fun _ => ℕ → R) (fun _ => 1)
    (fun _ f k => p.T * A (k+1) * f (k+1)) (j-i) i

def block (A : ℕ → R) (i j : ℕ) :=
  if i ≤ j then p.φ (A i * tailWord p A i j) else 1

def signed (A : ℕ → R) (n : ℕ) := p.φ (front (p.T-p.D) A n)

theorem tail_next (A : ℕ → R) {i j : ℕ} (h : i < j) :
    tailWord p A i j = p.T * A (i+1) * tailWord p A (i+1) j := by
  unfold tailWord
  rw [show j-i = j-(i+1)+1 by omega]

theorem block_valid {A : ℕ → R} (o : ∀ i, p.ok (A i)) {i j : ℕ} (h : i ≤ j) :
    p.ok (A i * tailWord p A i j) := by
  induction h using Nat.decreasingInduction with
  | self => simpa [tailWord] using o j
  | of_succ i hi ih =>
    rw [tail_next p A hi, ← mul_assoc, ← mul_assoc, mul_assoc _ (A _)]
    exact p.join (o i) ih

theorem signed_blocks {A : ℕ → R} (o : ∀ i, p.ok (A i)) :
    Blocks (block p A) (signed p A) := by
  have h : Clocks p.φ p.D (fun _ => p.T) A (front (p.T-p.D) A) (tailWord p A) :=
    ⟨p.split,rfl,fun _ => rfl,fun j => by simp [tailWord],fun _ _ => tail_next p A⟩
  constructor
  · intro j
    have e := clock_recurrence h j
    unfold Transfer.residual at e ⊢
    rw [show block p A 0 j = _ from if_pos (Nat.zero_le j)]
    refine Eq.trans (congrArg (_ + ·) ?_) e
    exact Finset.sum_congr rfl fun i hi => by
      have l : i+1 ≤ j := Finset.mem_range.mp hi
      rw [block, if_pos l]
      rfl
  · intro j
    simp [block]
  · intro j
    rw [block,if_pos (Nat.zero_le _)]
    exact p.nn (block_valid p o (Nat.zero_le j))
  · intro i j h
    rw [block,if_pos h,block]
    split
    · next l =>
        rw [tail_next p A l, ← mul_assoc, ← mul_assoc, mul_assoc _ (A _)]
        exact p.drop (o i) (block_valid p o l)
    · exact p.small (block_valid p o h)

end Marked
end
end

/-! Stationary -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [PartialOrder V]

/-- Acts, for instance, on the ordered space of bounded measurable functions.
No finite-state restriction is imposed on the posterior variable. -/
structure Stationary (V : Type*) [AddCommGroup V] [Module ℝ V] [PartialOrder V] where
  e : V
  positive : 0 ≤ e
  μ : V →ₗ[ℝ] ℝ
  prob : μ e = 1
  mono : Monotone μ
  S : Module.End ℝ V
  markov : ∀ v, 0 ≤ v → 0 ≤ S v
  fixed : S e = e
  invariant : ∀ v, μ (S v) = μ v

def posterior (s : Stationary V) : Clock (Module.End ℝ V) where
  φ := { toFun := fun a => s.μ (a s.e)
         map_add' := by simp
         map_smul' := by simp }
  T := s.S
  D := s.μ.smulRight s.e
  ok a := ∀ v : V, 0 ≤ v → 0 ≤ a v ∧ s.μ (a v) ≤ s.μ v
  split := by
    intro B C
    simp [Module.End.mul_apply,mul_comm]
  norm := s.prob
  unit := fun v h => ⟨h,le_rfl⟩
  join := by
    intro a b ha hb v hv
    have k := hb v hv
    have l := ha _ (s.markov _ k.1)
    exact ⟨l.1,l.2.trans ((s.invariant _).le.trans k.2)⟩
  drop := by
    intro a b ha hb
    exact (ha _ (s.markov _ (hb _ s.positive).1)).2.trans (s.invariant _).le
  nn := by
    intro a ha
    exact (map_zero s.μ).symm.le.trans (s.mono (ha _ s.positive).1)
  small := by
    intro a ha
    exact (ha _ s.positive).2.trans s.prob.le

theorem observable_valid (s : Stationary V) (a : Module.End ℝ V)
    (ha : ∀ v, 0 ≤ v → 0 ≤ a v ∧ a v ≤ v) : (posterior s).ok a :=
  fun _ hv => ⟨(ha _ hv).1,s.mono (ha _ hv).2⟩

theorem centered_clock (s : Stationary V) :
    (posterior s).T - (posterior s).D =
      s.S * (1 - s.μ.smulRight s.e) := by
  ext v
  simp [posterior, Module.End.mul_apply, s.fixed]

end Marked
end
end

/-! Prefix -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
variable {R : Type*} [Ring R] [Algebra ℝ R] {p : Clock R} {L : R}

def allowed (p : Clock R) (L : R) := L = p.T ∨ L = p.T-p.D

omit [Algebra ℝ R] in
theorem front_eq {A B : ℕ → R} {n : ℕ} (h : ∀ j, j ≤ n → A j = B j) :
    front L A n = front L B n := by
  induction n with
  | zero => exact h 0 le_rfl
  | succ n ih =>
    change front L A n * L * A (n+1) = front L B n * L * B (n+1)
    rw [ih (fun j hj => h j (by omega)),h _ le_rfl]

theorem plain_valid {A : ℕ → R} (o : ∀ i, p.ok (A i)) (n : ℕ) :
    p.ok (front p.T A n) := by
  induction n with
  | zero => exact o 0
  | succ n ih => exact p.join ih (o _)

theorem path_bound (h : allowed p L) {A : ℕ → R} (o : ∀ i, p.ok (A i)) (n : ℕ) :
    |p.φ (front L A n)| ≤ 1 := by
  rcases h with rfl|rfl
  · have r := plain_valid o n
    rw [abs_of_nonneg (p.nn r)]
    exact p.small r
  · exact interval_unit (signed_blocks p o) n

def past (p : Clock R) (L u : R) :=
  u = 1 ∨ ∃ (A : ℕ → R) (n : ℕ), (∀ i, p.ok (A i)) ∧ u = front L A n * L

theorem past_extend {u a : R} (e : past p L u) (ha : p.ok a) :
    ∃ (A : ℕ → R) (n : ℕ), (∀ i, p.ok (A i)) ∧ u*a = front L A n := by
  rcases e with rfl|⟨A,n,o,rfl⟩
  · exact ⟨fun _ => a,0,fun _ => ha,one_mul a⟩
  let B := fun j => if j ≤ n then A j else a
  refine ⟨B,n+1,fun j => ?_,?_⟩
  · dsimp [B]
    split
    · exact o _
    · exact ha
  · change _ = front L B n * L * B (n+1)
    rw [front_eq (B:=A) (fun j hj => if_pos hj : ∀ j, j ≤ n → B j = A j)]
    simp [B]

def straddle (n k : ℕ) (J : ℕ → ℕ → ℝ) :=
  ∑ i ∈ Finset.range k, ∑ j ∈ Finset.Ico k (n+1), J i j

theorem cut_pairs {n k : ℕ} {A : ℕ → R} (o : ∀ i, p.ok (A i))
    (hk : 0 < k) (kn : k ≤ n) (J : ℕ → ℕ → ℝ) (hj : ∀ i j, 0 ≤ J i j)
    (cov : ∀ i j, i < k → k ≤ j → j ≤ n →
      |block p A i j - block p A i (k-1)*block p A k j| ≤
        ∑ r ∈ Finset.Ico i k, ∑ t ∈ Finset.Ico k (j+1), J r t) :
    |signed p A n| ≤ min 1 (2*((n:ℝ)+1)^2*straddle n k J) := by
  have b := signed_blocks p o
  apply le_min (interval_unit b n)
  apply cut_bound b hk kn (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hj _ _)
  intro i j hi hjk hn
  refine (cov i j hi hjk hn).trans ?_
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.Ico i k ⊆ Finset.range k from fun _ h =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp h).2)
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => hj _ _))
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico le_rfl (Nat.succ_le_succ hn)) (fun _ _ _ => hj _ _)

end Marked
end
end

/-! Words -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
variable {R : Type*} [Ring R] [Algebra ℝ R] {p : Clock R} {L : R}
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → ι → R} {B E : Matrix ι ι ℝ}

def insertLinks (A : ι → ι → R) (E : Matrix ι ι ℝ) : Matrix ι ι R :=
  Matrix.of fun i j => E i j • A i j

def bridge (B : Matrix ι ι ℝ) (L : R) := insertLinks (fun _ _ => L) B

def term (A : ι → ι → R) (E B : Matrix ι ι ℝ) (L : R) (n : ℕ) : Matrix ι ι R :=
  (insertLinks A E * bridge B L) ^ n * insertLinks A E

def compress (p : Clock R) (W : Matrix ι ι R) : Matrix ι ι ℝ :=
  Matrix.of fun i j => p.φ (W i j)

def envelope (E B : Matrix ι ι ℝ) (n : ℕ) : Matrix ι ι ℝ := (E*B)^n*E

structure Normalized (p : Clock R) (A : ι → ι → R) (E B : Matrix ι ι ℝ) : Prop where
  ok : ∀ i j, p.ok (A i j)
  free : ∀ i j, 0 ≤ E i j
  bath : ∀ i j, 0 ≤ B i j

theorem term_step (A : ι → ι → R) (E B : Matrix ι ι ℝ) (L : R) (n : ℕ) (i j : ι) :
    term A E B L (n+1) i j =
      ∑ k, ∑ r, (E i k * B k r) • (A i k * L * term A E B L n r j) := by
  rw [term,pow_succ',mul_assoc,mul_assoc,mul_apply]
  change (∑ k, (E i k • A i k) * (bridge B L * term A E B L n) k j) = _
  apply sum_congr rfl
  intro k _
  rw [mul_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [bridge,insertLinks,of_apply,smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc]
  rw [mul_comm (B k r)]

theorem env_step (E B : Matrix ι ι ℝ) (n : ℕ) (i j : ι) :
    envelope E B (n+1) i j = ∑ k, ∑ r, (E i k * B k r) * envelope E B n r j := by
  rw [envelope,pow_succ',mul_assoc,mul_assoc,mul_apply]
  simp only [mul_apply,envelope,Finset.mul_sum,mul_assoc]

theorem prefixed_entry (d : Normalized p A E B) (h : allowed p L) (n : ℕ) (i j : ι)
    {u : R} (e : past p L u) : |p.φ (u * term A E B L n i j)| ≤ envelope E B n i j := by
  induction n generalizing u i with
  | zero =>
    simp only [term,envelope,pow_zero,one_mul,insertLinks,of_apply,mul_smul_comm,
      map_smul,smul_eq_mul,abs_mul,abs_of_nonneg (d.free i j)]
    obtain ⟨a,t,o,r⟩ := past_extend e (d.ok i j)
    rw [r]
    exact mul_le_of_le_one_right (d.free _ _) (path_bound h o t)
  | succ n ih =>
    rw [term_step,env_step,Finset.mul_sum,map_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro k _
    rw [Finset.mul_sum,map_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro r _
    have hp := mul_nonneg (d.free i k) (d.bath k r)
    rw [mul_smul_comm,map_smul,smul_eq_mul,abs_mul,abs_of_nonneg hp,← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp
    apply ih
    obtain ⟨a,t,o,r'⟩ := past_extend e (d.ok i k)
    exact Or.inr ⟨a,t,o,congrArg (· * L) r'⟩

theorem absolute_entry (d : Normalized p A E B) (h : allowed p L) (n : ℕ) (i j : ι) :
    |compress p (term A E B L n) i j| ≤ envelope E B n i j := by
  simpa only [one_mul,compress,of_apply] using prefixed_entry d h n i j (Or.inl rfl)

end Marked
end
end

/-! Split -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
variable {R : Type*} [Ring R] [Algebra ℝ R] {p : Clock R} {L : R}
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → ι → R} {B E : Matrix ι ι ℝ}

theorem powers {S : Type*} [Ring S] (X Y : S) (n : ℕ) :
    X^(n+1)-Y^(n+1) = ∑ k ∈ range (n+1), Y^k*(X-Y)*X^(n-k) := by
  let f (k : ℕ) := Y^k*X^(n+1-k)
  have e (k : ℕ) (hk : k ∈ range (n+1)) :
      Y^k*(X-Y)*X^(n-k) = f k - f (k+1) := by
    have := mem_range.mp hk
    simp only [f,Nat.add_sub_add_right,show n+1-k = n-k+1 by omega,
      pow_succ' X,pow_succ Y,mul_sub,sub_mul,mul_assoc]
  rw [sum_congr rfl e,sum_range_sub']
  simp [f]

omit [DecidableEq ι] in
theorem projected (p : Clock R) (X Y : Matrix ι ι R) (B : Matrix ι ι ℝ) :
    compress p (X * bridge B p.D * Y) = compress p X * (B * compress p Y) := by
  ext i j
  rw [Matrix.mul_assoc]
  simp only [compress,bridge,insertLinks,of_apply,mul_apply,Finset.mul_sum,
    map_sum,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [← mul_assoc,p.split]
  ring

def coeff (p : Clock R) (A : ι → ι → R) (E B : Matrix ι ι ℝ) (L : R) (n : ℕ) :=
  compress p (term A E B L n)

theorem split_order (p : Clock R) (A : ι → ι → R) (E B : Matrix ι ι ℝ) (n : ℕ) :
    coeff p A E B p.T (n+1) - coeff p A E B (p.T-p.D) (n+1) =
      ∑ k ∈ range (n+1), coeff p A E B (p.T-p.D) k * (B * coeff p A E B p.T (n-k)) := by
  let C := insertLinks A E
  let X := C * bridge B p.T
  let Y := C * bridge B (p.T - p.D)
  have e : X-Y = C * bridge B p.D := by
    rw [show X-Y = C*(bridge B p.T-bridge B (p.T-p.D)) from (mul_sub _ _ _).symm]
    congr 1
    ext i j
    simp [bridge,insertLinks,smul_sub]
  have h : term A E B p.T (n+1) - term A E B (p.T-p.D) (n+1) =
      ∑ k ∈ range (n+1), term A E B (p.T-p.D) k * bridge B p.D * term A E B p.T (n-k) := by
    change X^(n+1)*C - Y^(n+1)*C = _
    rw [← sub_mul,powers,e,Finset.sum_mul]
    apply sum_congr rfl
    intro k _
    change _ = Y^k*C * bridge B p.D * (X^(n-k)*C)
    simp only [mul_assoc]
  unfold coeff
  simp_rw [← projected]
  ext i j
  rw [Matrix.sub_apply]
  simp only [compress,of_apply,← map_sub,← Matrix.sub_apply,h,Matrix.sum_apply,map_sum]

end Marked
end
end

/-! Series -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
variable {R : Type*} [Ring R] [Algebra ℝ R] {p : Clock R} {L : R}
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → ι → R} {B E : Matrix ι ι ℝ}

structure Margin (E B : Matrix ι ι ℝ) (e b : ℝ) : Prop where
  e0 : 0 ≤ e
  b0 : 0 ≤ b
  er : ∀ i, ∑ j, E i j ≤ e
  br : ∀ i, ∑ j, B i j ≤ b
  strict : e*b < 1

variable {e b : ℝ}

theorem row_order (d : Normalized p A E B) (m : Margin E B e b) (n : ℕ) (i : ι) :
    ∑ j, envelope E B n i j ≤ e*(e*b)^n := by
  induction n generalizing i with
  | zero => simpa [envelope] using m.er i
  | succ n ih =>
    have q := m.e0
    have r := m.b0
    let c := e*(e*b)^n
    have cp : 0 ≤ c := by unfold c; positivity
    simp_rw [env_step]
    rw [sum_comm,show e*(e*b)^(n+1) = e*(b*c) by unfold c; ring]
    apply le_trans _ (mul_le_mul_of_nonneg_right (m.er i) (mul_nonneg r cp))
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro k _
    rw [sum_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (m.br k) cp) (d.free i k))
    rw [Finset.sum_mul,Finset.mul_sum]
    apply sum_le_sum
    intro l _
    rw [← Finset.mul_sum,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih l) (mul_nonneg (d.free _ _) (d.bath _ _))

theorem coeff_row (d : Normalized p A E B) (m : Margin E B e b)
    (h : allowed p L) (n : ℕ) (i : ι) :
    ∑ j, |coeff p A E B L n i j| ≤ e*(e*b)^n :=
  (sum_le_sum fun j _ => absolute_entry d h n i j).trans (row_order d m n i)

theorem coeff_sum (d : Normalized p A E B) (m : Margin E B e b)
    (h : allowed p L) (i j : ι) : Summable fun n => coeff p A E B L n i j := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (mul_nonneg m.e0 m.b0) m.strict).mul_left e)
  intro n
  rw [Real.norm_eq_abs]
  exact (single_le_sum (f := fun k => |coeff p A E B L n i k|)
    (fun _ _ => abs_nonneg _) (mem_univ j)).trans (coeff_row d m h n i)

def response (p : Clock R) (A : ι → ι → R) (E B : Matrix ι ι ℝ) (L : R) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑' n, coeff p A E B L n i j

theorem total_row (d : Normalized p A E B) (m : Margin E B e b)
    (h : allowed p L) (i : ι) :
    ∑ j, |response p A E B L i j| ≤ e/(1-e*b) := by
  have r := mul_nonneg m.e0 m.b0
  have z (j : ι) := (coeff_sum d m h i j).abs
  have u := summable_geometric_of_lt_one r m.strict
  calc
    _ ≤ ∑ j, ∑' n, |coeff p A E B L n i j| := by
      apply sum_le_sum
      intro j _
      rw [response,of_apply,← Real.norm_eq_abs]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (coeff_sum d m h i j).norm
    _ = ∑' n, ∑ j, |coeff p A E B L n i j| :=
      (Summable.tsum_finsetSum (fun j _ => z j)).symm
    _ ≤ ∑' n, e*(e*b)^n :=
      (summable_sum (s := univ) (fun j _ => z j)).tsum_le_tsum
        (fun n => coeff_row d m h n i) (u.mul_left e)
    _ = _ := by rw [tsum_mul_left,tsum_geometric_of_lt_one r m.strict,div_eq_mul_inv]

end Marked
end
end

/-! Renewal -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
variable {R : Type*} [Ring R] [Algebra ℝ R] {p : Clock R} {L : R}
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → ι → R} {B E : Matrix ι ι ℝ}

theorem cauchy {f g : ℕ → ℝ} {a b : ℝ} (fa : HasSum f a) (gb : HasSum g b) :
    HasSum (fun n => ∑ k ∈ range (n+1), f k * g (n-k)) (a*b) := by
  have t : Summable fun x : ℕ × ℕ => f x.1 * g x.2 :=
    (fa.summable.norm.mul_norm gb.summable.norm).of_norm
  rw [← fa.tsum_eq,← gb.tsum_eq,fa.summable.tsum_mul_tsum_eq_tsum_sum_range gb.summable t]
  exact (summable_sum_mul_range_of_summable_mul t).hasSum

omit [DecidableEq ι] in
theorem matrix_cauchy {F G : ℕ → Matrix ι ι ℝ} {X Y : Matrix ι ι ℝ}
    (fx : ∀ i j, HasSum (fun n => F n i j) (X i j))
    (gy : ∀ i j, HasSum (fun n => G n i j) (Y i j)) (i j : ι) :
    HasSum (fun n => (∑ k ∈ range (n+1), F k * (B * G (n-k))) i j) ((X*(B*Y)) i j) := by
  have s (l : ι) : HasSum (fun n => (B * G n) l j) ((B*Y) l j) := by
    simp only [mul_apply]
    exact hasSum_sum fun r _ => (gy r j).mul_left _
  rw [mul_apply]
  refine (hasSum_sum (s := univ) (fun l _ => cauchy (fx i l) (s l))).congr_fun ?_
  intro n
  rw [Matrix.sum_apply, sum_comm]
  rfl

theorem signed_renewal {e b : ℝ} (d : Normalized p A E B) (m : Margin E B e b) :
    response p A E B p.T = response p A E B (p.T-p.D) +
      response p A E B (p.T-p.D) * (B * response p A E B p.T) := by
  let G := coeff p A E B p.T
  let P := coeff p A E B (p.T-p.D)
  have g (i j : ι) : HasSum (fun n => G n i j) (response p A E B p.T i j) :=
    (coeff_sum d m (Or.inl rfl) i j).hasSum
  have f (i j : ι) : HasSum (fun n => P n i j) (response p A E B (p.T-p.D) i j) :=
    (coeff_sum d m (Or.inr rfl) i j).hasSum
  ext i j
  rw [Matrix.add_apply,add_comm,← sub_eq_iff_eq_add]
  have t := matrix_cauchy (B:=B) f g i j
  let u (n : ℕ) := G n i j - P n i j
  have v : HasSum (fun n => u (n+1)) _ := t.congr_fun fun n => by
    unfold u G P
    rw [← Matrix.sub_apply,split_order]
  have z := (hasSum_nat_add_iff (f:=u) 1).mp v
  have q : u 0 = 0 := by simp [u,G,P,coeff,term]
  simpa only [Finset.sum_range_one,q,add_zero] using ((g i j).sub (f i j)).unique z

end Marked
end
end

/-! Chain -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+1) → Bool → ℝ}

def sg (b : Bool) : ℝ := if b then 1 else -1
def step (r : ℝ) (a b : Bool) := (1+r * sg a * sg b)/2
def chain (r : ℝ) (v : Fin (n+1) → Bool → ℝ) (a : Spins n) :=
  (∏ i : Fin n, step r (a i.castSucc) (a i.succ)) * ∏ i, v i (a i)
def prob (r : ℝ) (v : Fin (n+1) → Bool → ℝ) (a : Spins n) :=
  chain r v a / ∑ b, chain r v b

def av {Ω : Type} [Fintype Ω] (p f : Ω → ℝ) : ℝ := ∑ x, p x * f x
def mean (p : Spins n → ℝ) (i : Fin (n+1)) := av p (fun a => spin a i)
def cov (p : Spins n → ℝ) (i j : Fin (n+1)) :=
  av p (fun a => centered p a i * centered p a j)
def third (p : Spins n → ℝ) (i j k : Fin (n+1)) :=
  av p (fun a => centered p a i * centered p a j * centered p a k)

theorem step_pos (hr : r ∈ Set.Ico (0:ℝ) 1) (a b : Bool) : 0 < step r a b := by
  rcases hr with ⟨l,u⟩
  cases a <;> cases b <;> simp [step,sg] <;> linarith

theorem chain_pos (hr : r ∈ Set.Ico (0:ℝ) 1) (o : ∀ i b, 0 < v i b) (a : Spins n) :
    0 < chain r v a :=
  mul_pos (prod_pos fun _ _ => step_pos hr _ _) (prod_pos fun _ _ => o _ _)

theorem chain_prob (hr : r ∈ Set.Ico (0:ℝ) 1) (o : ∀ i b, 0 < v i b) :
    (∀ a, 0 < prob r v a) ∧ ∑ a, prob r v a = 1 := by
  have h := chain_pos hr o
  have q : 0 < ∑ a, chain r v a := sum_pos (fun a _ => h a) univ_nonempty
  exact ⟨fun a => div_pos (h a) q, by simp only [prob, ← sum_div, div_self q.ne']⟩

theorem mean_le {p : Spins n → ℝ} (h : ∀ a, 0 < p a) (hp : ∑ a, p a = 1)
    (i : Fin (n+1)) : |mean p i| ≤ 1 := by
  apply (abs_sum_le_sum_abs _ _).trans
  simp [abs_of_pos (h _),spin,apply_ite abs,hp]

theorem cov_self {p : Spins n → ℝ} (hp : ∑ a, p a = 1) (i : Fin (n+1)) :
    cov p i i = 1 - mean p i ^ 2 := by
  have f (a : Spins n) :
      p a * (centered p a i * centered p a i) =
      p a * (1 + mean p i ^ 2) - (p a * spin a i) * (2 * mean p i) := by
    change p a * ((spin a i - mean p i) * (spin a i - mean p i)) = _
    unfold spin
    split <;> ring
  unfold cov av
  rw [sum_congr rfl (fun a _ => f a),sum_sub_distrib, ← sum_mul, ← sum_mul,hp]
  unfold mean av
  ring

theorem third_repeat {p : Spins n → ℝ} (hp : ∑ a, p a = 1) (i k : Fin (n+1)) :
    third p i i k = -2 * mean p i * cov p i k := by
  have z : ∑ a, p a * centered p a k = 0 := by
    simp only [centered,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul,sub_self]
  have f (a : Spins n) : p a * (centered p a i * centered p a i * centered p a k) =
      (1-mean p i^2) * (p a * centered p a k) +
      -2 * mean p i * (p a * (centered p a i * centered p a k)) := by
    change p a * ((spin a i - mean p i) * (spin a i - mean p i) * _) =
      _ + _ * (p a * ((spin a i - mean p i) * _))
    unfold spin
    split <;> ring
  unfold third av
  rw [sum_congr rfl (fun a _ => f a),sum_add_distrib,← mul_sum,z,mul_zero,zero_add,← mul_sum]
  rfl

end Marked
end
end

/-! Condition -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+2) → Bool → ℝ}

def part (r : ℝ) (w : Bool → ℝ) (b : Bool) := ∑ a, w a * step r a b
def outMean (r : ℝ) (w : Bool → ℝ) (b : Bool) :=
  (∑ a, w a * step r a b * sg a) / part r w b

theorem part_pos (hr : r ∈ Set.Ico (0:ℝ) 1) {w : Bool → ℝ} (o : ∀ b, 0 < w b)
    (b : Bool) : 0 < part r w b :=
  sum_pos (fun a _ => mul_pos (o _) (step_pos hr a b)) univ_nonempty

theorem affine (hr : r ∈ Set.Ico (0:ℝ) 1) {w : Bool → ℝ} (o : ∀ b, 0 < w b) :
    ∃ d c : ℝ, d ∈ Set.Icc 0 r ∧ ∀ b, outMean r w b = c + d*sg b := by
  let a := outMean r w true
  let b := outMean r w false
  refine ⟨(a-b)/2,(a+b)/2,?_,?_⟩
  · have pt := part_pos hr o true
    have pf := part_pos hr o false
    have e : (a-b)/2 = r * (w true*w false) / (part r w true * part r w false) := by
      unfold a b outMean
      field_simp
      simp [part,step,sg]
      ring
    rw [e]
    refine ⟨div_nonneg (mul_nonneg hr.1 (mul_pos (o _) (o _)).le) (mul_pos pt pf).le,?_⟩
    apply (div_le_iff₀ (mul_pos pt pf)).mpr
    apply mul_le_mul_of_nonneg_left _ hr.1
    have q : part r w true * part r w false =
        w true*w false + (1+r)*(1-r)*(w true-w false)^2/4 := by
      simp [part,step,sg]
      ring
    rw [q]
    have l := hr.1
    have u : 0 < 1-r := sub_pos.mpr hr.2
    exact le_add_of_nonneg_right (by positivity)
  · intro z
    cases z <;> simp [sg,a,b] <;> ring

def reduce (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (i : Fin (n+1)) (b : Bool) :=
  v i.succ b * if i = 0 then part r (v 0) b else 1

theorem reduce_pos (hr : r ∈ Set.Ico (0:ℝ) 1) (o : ∀ i b, 0 < v i b)
    (i : Fin (n+1)) (b : Bool) : 0 < reduce r v i b := by
  unfold reduce
  apply mul_pos (o _ _)
  split
  · exact part_pos hr (o 0) _
  · exact one_pos

def prepend (b : Bool) (a : Spins n) : Spins (n+1) := Fin.cons b a

theorem cons_weight (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (b : Bool) (a : Spins n) :
    chain r v (prepend b a) =
      v 0 b * step r b (a 0) *
      ((∏ i : Fin n, step r (a i.castSucc) (a i.succ)) * ∏ i : Fin (n+1), v i.succ (a i)) := by
  unfold chain prepend
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ (fun i => v i _)]
  simp only [Fin.castSucc_zero,Fin.cons_zero, Fin.cons_succ,Fin.castSucc_succ]
  ring

theorem reduce_weight (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (a : Spins n) :
    chain r (reduce r v) a =
      part r (v 0) (a 0) *
      ((∏ i : Fin n, step r (a i.castSucc) (a i.succ)) * ∏ i : Fin (n+1), v i.succ (a i)) := by
  simp only [chain,reduce,prod_mul_distrib]
  simp
  ring

end Marked
end
end

/-! Eliminate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+2) → Bool → ℝ}

theorem split_spins (f : Spins (n+1) → ℝ) :
    ∑ a, f a = ∑ a : Spins n, ∑ b : Bool, f (prepend b a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => Bool)) f,
    Fintype.sum_prod_type, sum_comm]
  rfl

theorem tail_weight (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (a : Spins n) :
    ∑ b, chain r v (prepend b a) = chain r (reduce r v) a := by
  simp_rw [cons_weight]
  rw [← sum_mul,reduce_weight]
  rfl

theorem partition_tail (r : ℝ) (v : Fin (n+2) → Bool → ℝ) :
    ∑ a, chain r v a = ∑ a, chain r (reduce r v) a := by
  rw [split_spins]
  exact sum_congr rfl fun a _ => tail_weight r v a

theorem marginal (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (a : Spins n) :
    ∑ b, prob r v (prepend b a) = prob r (reduce r v) a := by
  simp only [prob,← sum_div,tail_weight,partition_tail r v]

theorem tilted (hr : r ∈ Set.Ico (0:ℝ) 1) (o : ∀ i b, 0 < v i b) (a : Spins n) :
    ∑ b, prob r v (prepend b a)*sg b =
      prob r (reduce r v) a * outMean r (v 0) (a 0) := by
  rw [outMean]
  simp only [prob,partition_tail r v,cons_weight,reduce_weight,div_mul_eq_mul_div,← sum_div]
  simp_rw [mul_right_comm (v 0 _ * step _ _ _) _ (sg _)]
  rw [← sum_mul]
  have e := part_pos hr (o 0) (a 0)
  rw [mul_right_comm _ _ (_ / part _ _ _),mul_div_cancel₀ _ e.ne']

theorem mean_tail (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (i : Fin (n+1)) :
    mean (prob r v) i.succ = mean (prob r (reduce r v)) i := by
  unfold mean av
  rw [split_spins]
  apply sum_congr rfl
  intro a _
  simp only [spin,prepend,Fin.cons_succ]
  rw [← sum_mul]
  exact congrArg (· * spin a i) (marginal r v a)

theorem center_tail (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (i : Fin (n+1)) (a : Spins n) (b : Bool) :
    centered (prob r v) (prepend b a) i.succ = centered (prob r (reduce r v)) a i := by
  change spin (prepend b a) i.succ - mean (prob r v) i.succ = spin a i - mean _ i
  rw [mean_tail]
  simp [spin,prepend]

theorem regress (hr : r ∈ Set.Ico (0:ℝ) 1) (o : ∀ i b, 0 < v i b) :
    ∃ d ∈ Set.Icc 0 r, ∀ a : Spins n, (∑ b,
      prob r v (prepend b a) * centered (prob r v) (prepend b a) 0) =
      d * (prob r (reduce r v) a * centered (prob r (reduce r v)) a 0) := by
  obtain ⟨d,c,hd,h⟩ := affine hr (o 0)
  have e (a : Spins n) : ∑ b, prob r v (prepend b a)*spin (prepend b a) 0 =
      prob r (reduce r v) a * (c + d * spin a 0) := by
    rw [← show sg (a 0) = spin a 0 from rfl, ← h,← tilted hr o]
    simp [spin,prepend,sg]
  have m : mean (prob r v) 0 = c + d * mean (prob r (reduce r v)) 0 := by
    have z := (chain_prob hr (reduce_pos hr o)).2
    unfold mean av
    rw [split_spins,sum_congr rfl (fun a _ => e a)]
    simp only [mul_add, sum_add_distrib,← sum_mul,z,one_mul]
    rw [mul_sum]
    exact congrArg (c + ·) (sum_congr rfl fun _ _ => by ring)
  refine ⟨d,hd,fun a => ?_⟩
  simp only [centered,mul_sub,sum_sub_distrib,← sum_mul,e,marginal]
  unfold mean av at m
  rw [m]
  ring

end Marked
end
end

/-! Correlations -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+2) → Bool → ℝ}

theorem cov_tail (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (i j : Fin (n+1)) :
    cov (prob r v) i.succ j.succ = cov (prob r (reduce r v)) i j := by
  unfold cov av
  rw [split_spins]
  apply sum_congr rfl
  intro a _
  simp only [center_tail,← sum_mul,marginal]

theorem third_tail (r : ℝ) (v : Fin (n+2) → Bool → ℝ) (i j k : Fin (n+1)) :
    third (prob r v) i.succ j.succ k.succ = third (prob r (reduce r v)) i j k := by
  unfold third av
  rw [split_spins]
  apply sum_congr rfl
  intro a _
  simp only [center_tail,← sum_mul,marginal]

theorem slopes (hr : r ∈ Set.Ico (0:ℝ) 1) (o : ∀ i b, 0 < v i b) :
    ∃ d ∈ Set.Icc 0 r, (∀ j : Fin (n+1),
      cov (prob r v) 0 j.succ = d * cov (prob r (reduce r v)) 0 j) ∧
      ∀ j k : Fin (n+1), third (prob r v) 0 j.succ k.succ =
        d * third (prob r (reduce r v)) 0 j k := by
  obtain ⟨d,l,h⟩ := regress hr o
  refine ⟨d,l,fun j => ?_,fun j k => ?_⟩
  · unfold cov av
    rw [split_spins,mul_sum]
    apply sum_congr rfl
    intro a _
    simp only [center_tail,← mul_assoc,← sum_mul,h]
  · unfold third av
    rw [split_spins,mul_sum]
    apply sum_congr rfl
    intro a _
    simp only [center_tail,← mul_assoc,← sum_mul,h]

end Marked
end
end

/-! Bounds -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+1) → Bool → ℝ}

theorem variance_unit {p : Spins n → ℝ} (h : ∀ a, 0 < p a) (hp : ∑ a, p a = 1)
    (i : Fin (n+1)) : cov p i i ∈ Set.Icc (0:ℝ) 1 := by
  rw [cov_self hp]
  have q := mean_le h hp i
  exact ⟨by nlinarith [sq_abs (mean p i),abs_nonneg (mean p i)],by linarith [sq_nonneg (mean p i)]⟩

theorem chain_cov (hr : r ∈ Set.Ico (0:ℝ) 1) (o : ∀ i b, 0 < v i b)
    {i j : Fin (n+1)} (ij : i ≤ j) :
    cov (prob r v) i j ∈ Set.Icc 0 (r^(j.val-i.val)) := by
  induction n with
  | zero =>
    obtain rfl := (show i = j by omega)
    simpa using variance_unit (chain_prob hr o).1 (chain_prob hr o).2 i
  | succ n ih =>
    rcases j.eq_zero_or_eq_succ with rfl | ⟨j,rfl⟩
    · obtain rfl := le_antisymm ij (Fin.zero_le i)
      simpa using variance_unit (chain_prob hr o).1 (chain_prob hr o).2 0
    rcases i.eq_zero_or_eq_succ with rfl | ⟨i,rfl⟩
    · obtain ⟨d,⟨l,h⟩,e,_⟩ := slopes hr o
      rw [e,Fin.val_succ,Fin.val_zero,Nat.sub_zero,pow_succ']
      have t := ih (reduce_pos hr o) (Fin.zero_le j)
      rw [Fin.val_zero,Nat.sub_zero] at t
      exact ⟨mul_nonneg l t.1,mul_le_mul h t.2 t.1 hr.1⟩
    rw [cov_tail,Fin.val_succ,Fin.val_succ,Nat.add_sub_add_right]
    exact ih (reduce_pos hr o) (Fin.succ_le_succ_iff.mp ij)

theorem chain_third (hr : r ∈ Set.Ico (0:ℝ) 1) (o : ∀ i b, 0 < v i b)
    {i j k : Fin (n+1)} (ij : i ≤ j) (jk : j ≤ k) :
    |third (prob r v) i j k| ≤ 2*r^(k.val-i.val) := by
  induction n with
  | zero =>
    obtain rfl := (show i = j by omega)
    obtain ⟨p,q⟩ := chain_prob hr o
    have t := chain_cov hr o jk
    rw [third_repeat q,abs_mul,abs_mul,abs_neg,abs_of_nonneg t.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (mean_le p q _)) t.2 t.1 (by norm_num)
  | succ n ih =>
    by_cases e : i = j
    · subst j
      obtain ⟨p,q⟩ := chain_prob hr o
      have t := chain_cov hr o jk
      rw [third_repeat q,abs_mul,abs_mul,abs_neg,abs_of_nonneg t.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (mean_le p q _)) t.2 t.1 (by norm_num)
    obtain ⟨j,rfl⟩ := Fin.eq_succ_of_ne_zero (show j ≠ 0 from ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) (lt_of_le_of_ne ij e)))
    obtain ⟨k,rfl⟩ := Fin.eq_succ_of_ne_zero (show k ≠ 0 from ne_of_gt (lt_of_lt_of_le (Fin.succ_pos _) jk))
    have u := Fin.succ_le_succ_iff.mp jk
    rcases i.eq_zero_or_eq_succ with rfl | ⟨i,rfl⟩
    · obtain ⟨d,⟨l,h⟩,_,f⟩ := slopes hr o
      rw [f,abs_mul,abs_of_nonneg l,Fin.val_succ,Fin.val_zero,Nat.sub_zero,pow_succ',mul_left_comm]
      have t := ih (reduce_pos hr o) (Fin.zero_le j) u
      rw [Fin.val_zero,Nat.sub_zero] at t
      exact mul_le_mul h t (abs_nonneg _) hr.1
    rw [third_tail,Fin.val_succ,Fin.val_succ,Nat.add_sub_add_right]
    exact ih (reduce_pos hr o) (Fin.succ_le_succ_iff.mp ij) u

end Marked
end
end

/-! Score -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+1) → Bool → ℝ}

def kick (p : Spins n → ℝ) (k : Fin (n+1)) (c t : ℝ) (a : Spins n) :=
  p a * Real.exp (t * (c * spin a k)) /
    ∑ b, p b * Real.exp (t * (c * spin b k))

variable {p : Spins n → ℝ}
theorem kick_zero (hp : ∑ a, p a = 1) (k : Fin (n+1)) (c : ℝ) : kick p k c 0 = p := by
  ext a
  simp [kick,hp]

theorem score (hp : ∑ a, p a = 1) (k : Fin (n+1)) (c : ℝ) (a : Spins n) :
    HasDerivAt (fun t => kick p k c t a) (c * p a * centered p a k) 0 := by
  let W (x : Spins n) (t : ℝ) := p x * Real.exp (t * (c * spin x k))
  have der (x : Spins n) : HasDerivAt (W x) (c*(p x * spin x k)) 0 := by
    convert! (((hasDerivAt_id (0:ℝ)).mul_const (c * spin x k)).exp.const_mul (p x)) using 1
    simp
    ring
  have h : ∑ x, W x 0 = 1 := by simp [W,hp]
  convert! (der a).fun_div (HasDerivAt.fun_sum (u:=Finset.univ) (fun x _ => der x)) (by rw [h]; norm_num) using 1
  simp only [h,← mul_sum,centered]
  simp [W]
  ring

theorem centered_zero (hp : ∑ a, p a = 1) (i : Fin (n+1)) :
    ∑ a, p a * centered p a i = 0 := by
  simp only [centered,mul_sub,sum_sub_distrib,← sum_mul,hp,one_mul,sub_self]

theorem third_deriv (hp : ∑ a, p a = 1) (i j k : Fin (n+1)) (c : ℝ) :
    HasDerivAt (fun t => cov (kick p k c t) i j) (c * third p i j k) 0 := by
  let u (l : Fin (n+1)) := ∑ a, c * p a * centered p a k * spin a l
  have der (a : Spins n) := score hp k c a
  have cent (a : Spins n) (l : Fin (n+1)) :
      HasDerivAt (fun t => centered (kick p k c t) a l) (-u l) 0 := by
    have hh := (hasDerivAt_const (0:ℝ) (spin a l)).fun_sub
      (HasDerivAt.fun_sum (u:=Finset.univ) (fun b _ => (der b).mul_const (spin b l)))
    rw [zero_sub] at hh
    exact hh
  have w := HasDerivAt.fun_sum (u:=Finset.univ)
    (fun a _ => (der a).fun_mul ((cent a i).fun_mul (cent a j)))
  rw [kick_zero hp] at w
  convert! w using 1
  calc
    _ = ∑ a, (c * (p a * (centered p a i * centered p a j * centered p a k))
        - u i * (p a * centered p a j) - u j * (p a * centered p a i)) := by
      rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
        centered_zero hp,centered_zero hp]
      simp [third,av]
    _ = _ := sum_congr rfl fun _ _ => by ring

end Marked
end
end

/-! Mesh -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+1) → Bool → ℝ}

variable {Γ δ : ℝ} {x : Fin (n+1) → ℝ}
def regular (δ : ℝ) (x : Fin (n+1) → ℝ) :=
  ∀ i j, x j - x i = δ * ((j.val : ℝ) - i.val)

theorem sites (g : Grid) (l : ℕ) : regular (g.step l) (site g l) := by
  intro i j
  unfold site
  ring

theorem ordered (hd : 0 < δ) (m : regular δ x) : Monotone x := by
  intro i j h
  rw [← sub_nonneg,m]
  exact mul_nonneg hd.le (sub_nonneg.mpr (by exact_mod_cast Fin.le_def.mp h))

def rho (Γ δ : ℝ) := Real.exp (-2*Γ*δ)
theorem rho_range (ha : 0 < Γ) (hd : 0 < δ) : rho Γ δ ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (by nlinarith [mul_pos ha hd])⟩

theorem rho_free (Γ : ℝ) (hd : 0 < δ) (m : regular δ x) {i j : Fin (n+1)} (h : i ≤ j) :
    (rho Γ δ)^(j.val-i.val) = free (2*Γ) (x j-x i) := by
  unfold rho free
  rw [← Real.exp_nat_mul,Nat.cast_sub (Fin.le_def.mp h),
    abs_of_nonneg (sub_nonneg.mpr (ordered hd m h)),m]
  congr 1
  ring

theorem cov_symm (p : Spins n → ℝ) (i j : Fin (n+1)) : cov p i j = cov p j i :=
  sum_congr rfl fun _ _ => by ring

theorem third_swap (p : Spins n → ℝ) (i j k : Fin (n+1)) :
    third p i j k = third p j i k := sum_congr rfl fun _ _ => by ring
theorem third_right (p : Spins n → ℝ) (i j k : Fin (n+1)) :
    third p i j k = third p i k j := sum_congr rfl fun _ _ => by ring

theorem conditional_cov (ha : 0 < Γ) (hd : 0 < δ) (m : regular δ x)
    (o : ∀ i b, 0 < v i b) (i j : Fin (n+1)) :
    cov (prob (rho Γ δ) v) i j ∈ Set.Icc 0 (free (2*Γ) (x j-x i)) := by
  rcases le_total i j with l|l
  · rw [← rho_free Γ hd m l]
    exact chain_cov (rho_range ha hd) o l
  · rw [cov_symm,show free (2*Γ) (x j-x i) = free (2*Γ) (x i-x j) by
      unfold free; rw [abs_sub_comm], ← rho_free Γ hd m l]
    exact chain_cov (rho_range ha hd) o l

end Marked
end
end

/-! Marks -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+1) → Bool → ℝ}

variable {Γ δ : ℝ} {x : Fin (n+1) → ℝ}

theorem mark_symm (Γ a b c : ℝ) :
    free (2*Γ) (b-a) * smear Γ (b-a) (c-a) =
      free (2*Γ) (a-b) * smear Γ (a-b) (c-b) := by
  have e : intervalDistance (b-a) (c-a) = intervalDistance (a-b) (c-b) := by
    unfold intervalDistance
    rcases le_total a b with l|l
    · rw [min_eq_left (sub_nonneg.mpr l),max_eq_right (sub_nonneg.mpr l),
        min_eq_right (sub_nonpos.mpr l),max_eq_left (sub_nonpos.mpr l)]
      congr 2 <;> ring
    · rw [min_eq_right (sub_nonpos.mpr l),max_eq_left (sub_nonpos.mpr l),
        min_eq_left (sub_nonneg.mpr l),max_eq_right (sub_nonneg.mpr l)]
      congr 2 <;> ring
  unfold free smear
  rw [e,abs_sub_comm]

theorem free_third (ha : 0 < Γ) (hd : 0 < δ) (m : regular δ x)
    (o : ∀ i b, 0 < v i b) (i j k : Fin (n+1)) :
    |third (prob (rho Γ δ) v) i j k| ≤
      free (2*Γ) (x j-x i) * smear Γ (x j-x i) (x k-x i) := by
  wlog ij : i ≤ j generalizing i j
  · rw [third_swap,mark_symm]
    exact this j i (le_of_not_ge ij)
  have u := ordered hd m
  have z := u ij
  have h (l t b : Fin (n+1)) (lt : l ≤ t) (tb : t ≤ b) :=
    (chain_third (rho_range ha hd) o lt tb).trans_eq
      (congrArg (2 * ·) (rho_free Γ hd m (lt.trans tb)))
  unfold smear intervalDistance
  rw [min_eq_left (sub_nonneg.mpr z),max_eq_right (sub_nonneg.mpr z)]
  rcases le_total k i with ki|ik
  · rw [third_right,third_swap]
    apply (h k i j ki ij).trans_eq
    have := u ki
    rw [max_eq_left (by linarith : x k-x i-(x j-x i) ≤ 0-(x k-x i)),
      max_eq_right (by linarith : 0 ≤ 0-(x k-x i))]
    unfold free
    rw [abs_of_nonneg (sub_nonneg.mpr (by linarith : x k ≤ x j)),
      abs_of_nonneg (sub_nonneg.mpr z),mul_left_comm,← Real.exp_add]
    congr 2
    ring
  rcases le_total k j with kj|jk
  · rw [third_right]
    apply (h i k j ik kj).trans_eq
    have := u ik
    have := u kj
    rw [max_eq_left (max_le (by linarith) (by linarith)),mul_zero,Real.exp_zero]
    ring
  · apply (h i j k ij jk).trans_eq
    have := u jk
    rw [max_eq_right (by linarith : 0-(x k-x i) ≤ x k-x i-(x j-x i)),
      max_eq_right (by linarith : 0 ≤ x k-x i-(x j-x i))]
    unfold free
    rw [abs_of_nonneg (sub_nonneg.mpr (u ik)),
      abs_of_nonneg (sub_nonneg.mpr z),mul_left_comm,← Real.exp_add]
    congr 2
    ring

end Marked
end
end

/-! NormalizedMark -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {n : ℕ} {r : ℝ} {v : Fin (n+1) → Bool → ℝ}

variable {Γ δ : ℝ} {x : Fin (n+1) → ℝ}
def fields (δ h : ℝ) (g : Fin (n+1) → ℝ) (i : Fin (n+1)) (b : Bool) :=
  Real.exp ((δ*h+Real.sqrt δ*g i)*sg b)

def law (Γ δ h : ℝ) (g : Fin (n+1) → ℝ) := prob (rho Γ δ) (fields δ h g)

def shift (g : Fin (n+1) → ℝ) (k : Fin (n+1)) (t : ℝ) (i : Fin (n+1)) :=
  g i + if i = k then t else 0

theorem shift_weight (Γ δ h : ℝ) (g : Fin (n+1) → ℝ) (k : Fin (n+1))
    (t : ℝ) (a : Spins n) :
    chain (rho Γ δ) (fields δ h (shift g k t)) a =
    chain (rho Γ δ) (fields δ h g) a * Real.exp (t*(Real.sqrt δ * spin a k)) := by
  have f (i : Fin (n+1)) :
      fields δ h (shift g k t) i (a i) =
      fields δ h g i (a i) * (if i = k then Real.exp (t*(Real.sqrt δ * spin a k)) else 1) := by
    by_cases e : i = k
    · subst i
      simp only [fields,shift,if_true,← Real.exp_add]
      change Real.exp _ = Real.exp (_ + t * (Real.sqrt δ * sg (a k)))
      congr 1
      ring
    · simp [fields,shift,e]
  unfold chain
  simp_rw [f,prod_mul_distrib]
  simp [mul_assoc]

theorem shift_law (ha : 0 < Γ) (hd : 0 < δ) (h : ℝ) (g : Fin (n+1) → ℝ) (k : Fin (n+1))
    (t : ℝ) : law Γ δ h (shift g k t) = kick (law Γ δ h g) k (Real.sqrt δ) t := by
  have z : 0 < ∑ a, chain (rho Γ δ) (fields δ h g) a :=
    sum_pos (fun a _ => chain_pos (rho_range ha hd) (fun _ _ => Real.exp_pos _) a) univ_nonempty
  ext a
  simp only [law,kick,prob,shift_weight,div_mul_eq_mul_div,← sum_div]
  rw [div_div_div_cancel_right₀ z.ne']

def link (Γ δ h : ℝ) (x g : Fin (n+1) → ℝ) (i j : Fin (n+1)) :=
  cov (law Γ δ h g) i j / free (2*Γ) (x j-x i)

theorem link_unit (ha : 0 < Γ) (hd : 0 < δ) (m : regular δ x)
    (h : ℝ) (g : Fin (n+1) → ℝ) (i j : Fin (n+1)) :
    link Γ δ h x g i j ∈ Set.Icc (0:ℝ) 1 := by
  have c := conditional_cov ha hd m (v:=fields δ h g) (fun _ _ => Real.exp_pos _) i j
  have t : 0 < free (2*Γ) (x j-x i) := Real.exp_pos _
  exact ⟨div_nonneg c.1 t.le,div_le_one_of_le₀ c.2 t.le⟩

theorem normalized_mark (ha : 0 < Γ) (hd : 0 < δ) (m : regular δ x)
    (h : ℝ) (g : Fin (n+1) → ℝ) (i j k : Fin (n+1)) :
    ∃ u : ℝ, HasDerivAt (fun t => link Γ δ h x (shift g k t) i j) u 0 ∧
      |u| ≤ Real.sqrt δ * smear Γ (x j-x i) (x k-x i) := by
  have s : ∑ a, law Γ δ h g a = 1 :=
    (chain_prob (rho_range ha hd) (v:=fields δ h g) (fun _ _ => Real.exp_pos _)).2
  refine ⟨Real.sqrt δ * third (law Γ δ h g) i j k / free (2*Γ) (x j-x i),?_,?_⟩
  · simp_rw [link,shift_law ha hd]
    exact (third_deriv s i j k (Real.sqrt δ)).div_const _
  have t : 0 < free (2*Γ) (x j-x i) := Real.exp_pos _
  rw [abs_div,abs_of_pos t,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),div_le_iff₀ t,mul_assoc,
      mul_comm (smear _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (free_third ha hd m (v:=fields δ h g) (fun _ _ => Real.exp_pos _) i j k) (Real.sqrt_nonneg _)

end Marked
end
end

/-! Profile -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

structure Profile (f : ℝ → ℝ) : Prop where
  int : Integrable f
  nn : ∀ t, 0 ≤ f t
  dec : ∀ {x y : ℝ}, |x| ≤ |y| → f y ≤ f x

theorem free_profile {a : ℝ} (ha : 0 < a) : Profile (free a) where
  int := (free_integral a ha).1
  nn _ := (Real.exp_pos _).le
  dec h := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha.le))

theorem bath_profile {K : ℝ → ℝ} (sk : Spectral K) (hi : Integrable K) : Profile K := by
  refine ⟨hi,(spectral_basic sk).2,?_⟩
  obtain ⟨μ,hp,hw,rfl⟩ := sk
  intro x y h
  by_cases e : μ = 0
  · simp [e,line]
  have a : Inelastic μ := ⟨hw,e⟩
  apply integral_mono_ae (line_int a _) (line_int a _)
  filter_upwards [hw] with w l
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr l.le))

def snap (δ t : ℝ) :=
  if 0 < t then δ * (⌈t/δ⌉ : ℤ) else δ * (⌊t/δ⌋ : ℤ)

def discrete (δ : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (dm f).map (snap δ) + ENNReal.ofReal (δ*f 0) • Measure.dirac 0

theorem snap_meas (δ : ℝ) : Measurable (snap δ) := by
  unfold snap
  have a : Monotone (fun t : ℝ => (⌈t⌉ : ℝ)) := fun _ _ h => Int.cast_le.mpr (Int.ceil_mono h)
  have b : Monotone (fun t : ℝ => (⌊t⌋ : ℝ)) := fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)
  exact Measurable.ite measurableSet_Ioi (measurable_const.mul
    (a.measurable.comp (measurable_id.div_const δ))) (measurable_const.mul
    (b.measurable.comp (measurable_id.div_const δ)))

theorem snap_distance {δ : ℝ} (d : 0 < δ) (t : ℝ) : |snap δ t - t| ≤ δ := by
  rw [abs_le,snap]
  split
  · have h := mul_le_mul_of_nonneg_left (Int.le_ceil (t/δ)) d.le
    have l := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (t/δ)) d
    rw [mul_div_cancel₀ _ d.ne'] at h
    rw [mul_add,mul_div_cancel₀ _ d.ne'] at l
    constructor <;> linarith
  · have h := mul_le_mul_of_nonneg_left (Int.floor_le (t/δ)) d.le
    have l := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (t/δ)) d
    rw [mul_div_cancel₀ _ d.ne'] at h
    rw [mul_add,mul_div_cancel₀ _ d.ne'] at l
    constructor <;> linarith

variable {f : ℝ → ℝ} {δ : ℝ}

theorem discrete_mass (p : Profile f) (d : 0 < δ) :
    discrete δ f univ = ENNReal.ofReal ((∫ x, f x) + δ * f 0) := by
  rw [discrete,Measure.add_apply,Measure.smul_apply,Measure.map_apply (snap_meas δ)
    MeasurableSet.univ,preimage_univ,dm_total p.int p.nn,
    ENNReal.ofReal_add (integral_nonneg p.nn) (mul_nonneg d.le (p.nn _))]
  simp

theorem discrete_fin (p : Profile f) (d : 0 < δ) : IsFiniteMeasure (discrete δ f) :=
  ⟨by rw [discrete_mass p d]; exact ENNReal.ofReal_lt_top⟩

end Marked
end
end

/-! Cells -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

variable {f : ℝ → ℝ} {δ : ℝ}
theorem cell_bound (p : Profile f) {x : ℝ} {S : Set ℝ}
    (ms : MeasurableSet S) (vol : volume S = ENNReal.ofReal δ)
    (h : ∀ t ∈ S, snap δ t = x ∧ |t| ≤ |x|) :
    ENNReal.ofReal (δ * f x) ≤ discrete δ f {x} := by
  have m := measurableSet_singleton x
  rw [discrete,Measure.add_apply,Measure.map_apply (snap_meas _) m]
  apply le_add_right
  apply le_trans _ (measure_mono (μ:=dm f) (show S ⊆ snap δ ⁻¹' {x} from
    fun t ht => (h t ht).1))
  rw [dm,withDensity_apply _ ms,mul_comm,ENNReal.ofReal_mul (p.nn x),← vol,
    ← setLIntegral_const]
  exact setLIntegral_mono' ms fun t ht => ENNReal.ofReal_le_ofReal (p.dec (h t ht).2)

theorem single_bound (p : Profile f) (d : 0 < δ) (z : ℤ) :
    ENNReal.ofReal (δ*f (δ*z)) ≤ discrete δ f {δ*z} := by
  rcases lt_trichotomy z 0 with neg | e | pos
  · have a : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    have b := mul_le_mul_of_nonneg_left a d.le
    apply cell_bound p (S:=Ico (δ*z) (δ*z+δ)) measurableSet_Ico (by simp)
    rintro t ⟨u,l⟩
    have t0 : t ≤ 0 := by linarith
    have r : ⌊t/δ⌋ = z := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ d).mpr (by linarith),(div_lt_iff₀ d).mpr (by linarith)⟩
    rw [snap,if_neg (not_lt.mpr t0),r,abs_of_nonpos t0,abs_of_nonpos (u.trans t0)]
    exact ⟨rfl,neg_le_neg u⟩
  · subst z
    simp only [Int.cast_zero,mul_zero,discrete,Measure.add_apply,Measure.smul_apply]
    apply le_add_left
    simp
  · have a : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    have b := mul_le_mul_of_nonneg_left a d.le
    apply cell_bound p (S:=Ioc (δ*z-δ) (δ*z)) measurableSet_Ioc (by simp)
    rintro t ⟨u,l⟩
    have t0 : 0 < t := by linarith
    have r : ⌈t/δ⌉ = z := Int.ceil_eq_iff.mpr
      ⟨(lt_div_iff₀ d).mpr (by linarith),(div_le_iff₀ d).mpr (by linarith)⟩
    rw [snap,if_pos t0,r,abs_of_pos t0,abs_of_pos (t0.trans_le l)]
    exact ⟨rfl,l⟩

end Marked
end
end

/-! Dominate -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

theorem atomic_order {ι : Type} [Fintype ι] {x w : ι → ℝ} {U : Measure ℝ}
    (inj : Function.Injective x) (u : ∀ i, ENNReal.ofReal (w i) ≤ U {x i}) :
    atoms x w ≤ U := by
  refine Measure.le_iff.mpr fun s _ => ?_
  let F := fun i => s ∩ {x i}
  have m : ∀ i, MeasurableSet (F i) := by
    intro i
    by_cases h : x i ∈ s
    · simp [F,Set.inter_singleton_of_mem h]
    · simp [F,Set.inter_singleton_eq_empty.mpr h]
  have d : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint F := by
    intro i _ j _ h
    exact Disjoint.mono inter_subset_right inter_subset_right
      (Set.disjoint_singleton.mpr (inj.ne h))
  rw [atoms,Measure.finsetSum_apply]
  apply le_trans _ (measure_mono (μ:=U) (show (⋃ i ∈ (Finset.univ : Finset ι), F i) ⊆ s from
    iUnion₂_subset fun _ _ => inter_subset_left))
  rw [measure_biUnion_finset d (fun i _ => m i)]
  apply Finset.sum_le_sum
  intro i _
  rw [Measure.smul_apply,Measure.dirac_apply]
  by_cases h : x i ∈ s
  · simpa [F,h,Set.inter_singleton_of_mem h] using u i
  · simp [h]

variable {n : ℕ} {f : ℝ → ℝ} {δ : ℝ} {x : Fin (n+1) → ℝ}

theorem translated_order (p : Profile f) (d : 0 < δ) (m : regular δ x)
    (i : Fin (n+1)) {w : Fin (n+1) → ℝ} (h : ∀ j, w j ≤ δ * f (x j-x i)) :
    atoms (fun j => x j-x i) w ≤ discrete δ f := by
  apply atomic_order
  · intro j k l
    simp only [m i j,m i k,mul_right_inj' d.ne',sub_left_inj] at l
    exact Fin.ext (by exact_mod_cast l)
  intro j
  apply (ENNReal.ofReal_le_ofReal (h j)).trans
  rw [m]
  simpa only [Int.cast_sub,Int.cast_natCast] using single_bound p d ((j.val:ℤ)-i.val)

theorem row_mass (p : Profile f) (d : 0 < δ) (m : regular δ x) (i : Fin (n+1)) :
    ∑ j, δ*f (x i-x j) ≤ (∫ t, f t) + δ*f 0 := by
  have u := translated_order p d m i (w:=fun j => δ*f (x i-x j))
    (fun j => mul_le_mul_of_nonneg_left (p.dec (abs_sub_comm _ _).le) d.le)
  have e := u univ
  rw [discrete_mass p d,atoms,Measure.finsetSum_apply] at e
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one] at e
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg d.le (p.nn _))] at e
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (integral_nonneg p.nn)
    (mul_nonneg d.le (p.nn _)))).mp e

end Marked
end
end

/-! Weak -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

variable {f : ℝ → ℝ} {δ : ℝ}
theorem snap_limit (g : Grid) (t : ℝ) :
    Tendsto (fun n => snap (g.step n) t) atTop (𝓝 t) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ g.fine
  intro n
  rw [Real.dist_eq]
  exact snap_distance (g.pos n) t

theorem snap_char (P : Measure ℝ) [IsFiniteMeasure P] (g : Grid) (s : ℝ) :
    Tendsto (fun n => charFun (P.map (snap (g.step n))) s) atTop (𝓝 (charFun P s)) := by
  simp only [charFun_apply_real,integral_map (snap_meas _).aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun t : ℝ => Complex.exp (↑s * ↑t * Complex.I)) _)]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
  · intro n
    filter_upwards with t
    rw [← Complex.ofReal_mul,Complex.norm_exp_ofReal_mul_I]
  · filter_upwards with t
    exact (show Continuous (fun x : ℝ => Complex.exp (↑s * ↑x * Complex.I)) by fun_prop
      ).continuousAt.tendsto.comp (snap_limit g t)
  · intro n
    have h := snap_meas (g.step n)
    fun_prop

theorem discrete_char (p : Profile f) (g : Grid) (s : ℝ) :
    Tendsto (fun n => charFun (discrete (g.step n) f) s) atTop (𝓝 (charFun (dm f) s)) := by
  let := dm_finite p.int p.nn
  have h (n : ℕ) : charFun (discrete (g.step n) f) s =
      charFun ((dm f).map (snap (g.step n))) s + ↑(g.step n * f 0) := by
    have : IsFiniteMeasure (ENNReal.ofReal (g.step n*f 0) • Measure.dirac (0:ℝ)) := by
      constructor
      simp [Measure.smul_apply]
    rw [discrete,char_add]
    congr 1
    rw [charFun_apply_real,integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal (mul_nonneg (g.pos n).le (p.nn _))]
    simp
  simp_rw [h]
  simpa using (snap_char (dm f) g s).add ((Complex.continuous_ofReal.tendsto _).comp
    (g.fine.mul_const (f 0)))

end Marked
end
end

/-! FreeCharge -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

def zeroBath (_ : ℝ) : ℝ := 0
theorem zero_spectral : Spectral zeroBath :=
  ⟨0,inferInstance,by simp, by ext t; simp [zeroBath,line]⟩

def diagonalRecord (t : ℝ) : Record := (t,t,|t|)
def freeRecord (Γ : ℝ) (q : ℕ) : Measure Record :=
  if q = 0 then (dm (fun t => free Γ t / 1024)).map diagonalRecord else 0

theorem record_length (Γ : ℝ) (q : ℕ) :
    (freeRecord Γ q).map (fun z => z.2.2) ≤ paths Γ zeroBath q := by
  by_cases h : q = 0
  · subst q
    rw [freeRecord,if_pos rfl,Measure.map_map (by fun_prop) (by unfold diagonalRecord; fun_prop),
      paths,walk_zero]
    apply Measure.le_add_right
    apply Measure.le_iff.mpr
    intro s hs
    rw [lengths,Measure.map_apply (by unfold diagonalRecord; fun_prop) hs,
      Measure.map_apply (by fun_prop) hs]
    apply withDensity_mono
    filter_upwards with t
    exact ENNReal.ofReal_le_ofReal (div_le_self (Real.exp_pos _).le (by norm_num))
  · simp [freeRecord,h,Measure.zero_le]

theorem record_local (Γ : ℝ) (q : ℕ) :
    ∀ᵐ z ∂freeRecord Γ q, localize q z := by
  by_cases h : q = 0
  · subst q
    rw [freeRecord,if_pos rfl, ae_map_iff (by unfold diagonalRecord; fun_prop)
      (by unfold localize; simp only [Set.ofPred_and]; refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_) <;> apply measurableSet_le <;> fun_prop)] 
    filter_upwards with t
    simp [localize,diagonalRecord,span]
    linarith [abs_nonneg t]
  · simp [freeRecord,h]

theorem base_charge (Γ : ℝ) :
    charge Γ zeroBath 0 (freeRecord Γ 0) = dm (free (2*Γ)) := by
  ext s hs
  have m : MeasurableSet ((Prod.fst : Record → ℝ) ⁻¹' s) := hs.preimage measurable_fst
  have l : Measurable diagonalRecord := by unfold diagonalRecord; fun_prop
  have a : Measurable (fun z => ENNReal.ofReal (fee Γ zeroBath 0 z)) := by
    unfold fee free zeroBath
    fun_prop
  rw [charge,Measure.map_apply measurable_fst hs,withDensity_apply _ m,
    freeRecord,if_pos rfl,setLIntegral_map m a l,dm,dm,
    restrict_withDensity (m.preimage l),lintegral_withDensity_eq_lintegral_mul _
      (by unfold free; fun_prop) (g:=fun t => ENNReal.ofReal (fee Γ zeroBath 0 (diagonalRecord t))) (a.comp l), withDensity_apply _ hs]
  change (∫⁻ t in s, _ ∂volume) = _
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply,fee,diagonalRecord,zeroBath,Nat.cast_zero,
    zero_add,one_pow,mul_one,add_zero]
  rw [← ENNReal.ofReal_mul (div_nonneg (show 0 ≤ free Γ t from (Real.exp_pos _).le) (by norm_num))]
  congr 1
  have e : free (2*Γ) t = free Γ t * free Γ t := by
    rw [free,free,← Real.exp_add]
    congr 1
    ring
  rw [e]
  ring

theorem charge_sum (Γ : ℝ) :
    Measure.sum (fun q => charge Γ zeroBath q (freeRecord Γ q)) = dm (free (2*Γ)) := by
  ext s hs
  rw [Measure.sum_apply _ hs,tsum_eq_single 0,base_charge]
  intro q hq
  simp [charge,freeRecord,hq]

end Marked
end
end

/-! Zero -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

variable {n : ℕ} {Γ δ : ℝ}

theorem no_bath_weight (Γ δ h : ℝ) (x : Fin (n+1) → ℝ) (a : Spins n) :
    weight Γ δ h zeroBath x a = chain (rho Γ δ) (fields δ h 0) a := by
  simp only [weight,zeroBath,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,
    chain,fields,Pi.zero_apply,← Real.exp_sum,← Finset.mul_sum]
  rfl

theorem no_bath_law (Γ δ h : ℝ) (x : Fin (n+1) → ℝ) :
    gibbs Γ δ h zeroBath x = law Γ δ h 0 := by
  ext a
  simp only [gibbs,no_bath_weight,law,prob]

theorem no_bath_proper (a : 0 < Γ) (sk : Spectral zeroBath)
    (g : Grid) (h : ℝ) (l : ℕ) (i j : Fin (g.edges l+1)) :
    finiteProper g a sk h l i j =
      g.step l * cov (law Γ (g.step l) h 0) i j := by
  have q : finiteBath g zeroBath l = 0 := by
    ext
    simp [finiteBath,bathMatrix,zeroBath]
  have e := grid_renewal g a sk h l
  rw [q,zero_mul,mul_zero,add_zero] at e
  rw [← e]
  simp only [finiteSpin,spinMatrix,gram,Matrix.of_apply,no_bath_law,cov,av,
    Finset.mul_sum,mul_assoc]

theorem free_variation (a : 0 < Γ) (sk : Spectral zeroBath)
    (g : Grid) (h : ℝ) (l : ℕ) (i : Fin (g.edges l+1)) :
    variation (site g l) (finiteProper g a sk h l) i ≤ discrete (g.step l) (free (2*Γ)) := by
  apply translated_order (free_profile (by positivity)) (g.pos l) (sites g l)
  intro j
  have c := conditional_cov a (g.pos l) (sites g l)
    (v:=fields (g.step l) h 0) (fun _ _ => Real.exp_pos _) i j
  rw [no_bath_proper,law,abs_of_nonneg (mul_nonneg (g.pos l).le c.1)]
  exact mul_le_mul_of_nonneg_left c.2 (g.pos l).le

theorem marked_zero (a : 0 < Γ) (sk : Spectral zeroBath) (g : Grid) (h : ℝ) :
    MarkedBound g a sk h := by
  have p := free_profile (by positivity : 0 < 2*Γ)
  refine ⟨fun n => discrete (g.step n) (free (2*Γ)),freeRecord Γ,
    fun n => discrete_fin p (g.pos n), free_variation a sk g h,record_length Γ,
    record_local Γ,fun s => ?_⟩
  rw [charge_sum]
  exact discrete_char p g s

end Marked
end
end

/-! Margin -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

def eu (Γ δ : ℝ) := 1/Γ + δ
def bu (K : ℝ → ℝ) (δ : ℝ) := (∫ t, K t) + δ * K 0
def freeMatrix {ι : Type} (Γ δ : ℝ) (x : ι → ℝ) := bathMatrix x δ (free (2*Γ))

variable {n : ℕ} {Γ δ : ℝ} {K : ℝ → ℝ} {x : Fin (n+1) → ℝ}
theorem margin (a : 0 < Γ) (d : 0 < δ) (p : Profile K) (m : regular δ x)
    (l : eu Γ δ * bu K δ < 1) :
    Margin (freeMatrix Γ δ x) (bathMatrix x δ K) (eu Γ δ) (bu K δ) := by
  refine ⟨by unfold eu; positivity,
    add_nonneg (integral_nonneg p.nn) (mul_nonneg d.le (p.nn _)),fun i => ?_,
    row_mass p d m,l⟩
  have u : 0 < 2 * Γ := by positivity
  have z := row_mass (free_profile u) d m i
  rw [(free_integral _ u).2,show 2/(2*Γ) = 1/Γ by field_simp,
    show free (2*Γ) 0 = 1 by simp [free],mul_one] at z
  exact z

theorem fine_margin (a : 0 < Γ) (hk : (∫ t, K t) < Γ) (g : Grid) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ᶠ n in atTop,
      eu Γ (g.step n) * bu K (g.step n) ≤ θ ∧ eu Γ (g.step n) ≤ 1/Γ + 1 := by
  have h : (1/Γ)*(∫ t, K t) < 1 := by
    rw [one_div,inv_mul_lt_iff₀ a,mul_one]
    exact hk
  obtain ⟨θ,b,c⟩ := exists_between h
  have f : Tendsto (fun n => eu Γ (g.step n)) atTop (𝓝 (1/Γ)) := by
    simpa [eu] using g.fine.const_add (1/Γ)
  have k : Tendsto (fun n => bu K (g.step n)) atTop (𝓝 (∫ t, K t)) := by
    simpa [bu] using (g.fine.mul_const (K 0)).const_add (∫ t, K t)
  refine ⟨θ,c,?_⟩
  filter_upwards [(f.mul k).eventually (gt_mem_nhds b),g.fine.eventually
    (gt_mem_nhds (zero_lt_one' ℝ))] with n l u
  exact ⟨l.le, add_le_add_right u.le _⟩

variable {R : Type*} [Ring R] [Algebra ℝ R]
theorem normalized_grid {p : Clock R} {A : Fin (n+1) → Fin (n+1) → R}
    (d : 0 < δ) (k : Profile K) (x : Fin (n+1) → ℝ) (o : ∀ i j, p.ok (A i j)) :
    Normalized p A (freeMatrix Γ δ x) (bathMatrix x δ K) :=
  ⟨o,fun _ _ => mul_nonneg d.le (Real.exp_pos _).le,
    fun _ _ => mul_nonneg d.le (k.nn _)⟩

theorem grid_identify (a : 0 < Γ) (sk : Spectral K) (ki : Integrable K)
    (g : Grid) (h : ℝ) (l : ℕ) (p : Clock R) (A : Fin (g.edges l+1) → Fin (g.edges l+1) → R)
    (o : ∀ i j, p.ok (A i j))
    (fine : eu Γ (g.step l)*bu K (g.step l) < 1)
    (id : finiteSpin g Γ h K l =
      response p A (freeMatrix Γ (g.step l) (site g l)) (finiteBath g K l) p.T) :
    finiteProper g a sk h l =
      response p A (freeMatrix Γ (g.step l) (site g l)) (finiteBath g K l) (p.T-p.D) := by
  apply (open_renewal a (g.pos l) h sk (site g l)).unique (grid_renewal g a sk h l)
  change finiteSpin g Γ h K l = _ + _ * (finiteBath g K l * finiteSpin g Γ h K l)
  rw [id]
  exact signed_renewal (normalized_grid (g.pos l) (bath_profile sk ki) _ o)
    (margin a (g.pos l) (bath_profile sk ki) (sites g l) fine)

end Marked
end
end

/-! RowComposition -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

open Matrix Finset
variable {ι : Type} [Fintype ι] {x : ι → ℝ}
  {A C : Matrix ι ι ℝ} {U V : Measure ℝ}

theorem compose_row [SFinite V] (inj : Function.Injective x)
    (a : ∀ i j, 0 ≤ A i j) (c : ∀ i j, 0 ≤ C i j)
    (u : ∀ i, posRow x A i ≤ U) (v : ∀ i, posRow x C i ≤ V) (i : ι) :
    posRow x (A*C) i ≤ U ∗ V := by
  apply le_trans _ (Measure.map_mono (Measure.prod_mono (u i) (le_refl V)) (by fun_prop :
    Measurable (fun z : ℝ × ℝ => z.1+z.2)))
  apply atomic_order (fun _ _ e => inj (sub_left_inj.mp e))
  intro j
  have m : MeasurableSet ({x j-x i} : Set ℝ) := measurableSet_singleton _
  have h : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
  rw [Measure.map_apply h m,Measure.prod_apply (m.preimage h),posRow,atoms,
    lintegral_finsetSum_measure,mul_apply,ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (a i k) (c k j))]
  apply sum_le_sum
  intro k _
  rw [lintegral_smul_measure,lintegral_dirac,smul_eq_mul,ENNReal.ofReal_mul (a _ _)]
  apply mul_le_mul_right
  apply le_trans _ (v k _)
  rw [posRow,atoms,Measure.finsetSum_apply]
  apply le_trans _ (single_le_sum (f:=fun r => (ENNReal.ofReal (C k r) •
      Measure.dirac (x r-x k)) ((Prod.mk (x k-x i)) ⁻¹' ((fun z : ℝ × ℝ => z.1+z.2) ⁻¹' {x j-x i})))
    (fun _ _ => bot_le) (mem_univ j))
  rw [Measure.smul_apply,Measure.dirac_apply_of_mem,smul_eq_mul,mul_one]
  change x k-x i + (x j-x k) = x j-x i
  ring

theorem regular_inj {n : ℕ} {δ : ℝ} {y : Fin (n+1) → ℝ} (d : 0 < δ)
    (m : regular δ y) : Function.Injective y := by
  intro i j h
  have e := m i j
  rw [h,sub_self,eq_comm,mul_eq_zero,or_iff_right d.ne',sub_eq_zero] at e
  exact Fin.ext (by exact_mod_cast e.symm)

theorem sampled {n : ℕ} {δ : ℝ} {y : Fin (n+1) → ℝ} {f : ℝ → ℝ}
    (p : Profile f) (d : 0 < δ) (m : regular δ y) (i : Fin (n+1)) :
    posRow y (bathMatrix y δ f) i ≤ discrete δ f :=
  translated_order p d m i fun _ => mul_le_mul_of_nonneg_left
    (p.dec (abs_sub_comm _ _).le) d.le

end Marked
end
end

/-! SeriesOrder -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
variable {R : Type*} [Ring R] [Algebra ℝ R] {p : Clock R} {L : R}
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → ι → R} {B E : Matrix ι ι ℝ}

variable {U V : Measure ℝ} [IsFiniteMeasure U] [IsFiniteMeasure V] {x : ι → ℝ}

theorem env_order (inj : Function.Injective x) (a : ∀ i j, 0 ≤ E i j) (c : ∀ i j, 0 ≤ B i j)
    (u : ∀ i, posRow x E i ≤ U) (v : ∀ i, posRow x B i ≤ V) (n : ℕ) :
    (∀ i j, 0 ≤ envelope E B n i j) ∧ ∀ i, posRow x (envelope E B n) i ≤ series U V n := by
  induction n with
  | zero => simpa [envelope,series_zero] using And.intro a u
  | succ n ih =>
    have b : ∀ i j, 0 ≤ (B*E) i j := fun i j => by
      rw [mul_apply]; exact sum_nonneg fun k _ => mul_nonneg (c i k) (a k j)
    have q : envelope E B (n+1) = envelope E B n * (B*E) := by
      simp only [envelope,pow_succ,mul_assoc]
    have : IsFiniteMeasure (V ∗ U) := by unfold Measure.conv; infer_instance
    rw [q,series_next]
    refine ⟨fun i j => ?_,compose_row inj ih.1 b ih.2 (compose_row inj c a v u)⟩
    rw [mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (b k j)

omit [DecidableEq ι] in
theorem scalar_atom {x w : ι → ℝ} (i : ι) :
    ENNReal.ofReal (w i) ≤ atoms x w {x i} := by
  rw [atoms,Measure.finsetSum_apply]
  apply le_trans _ (single_le_sum (f:=fun k =>
    (ENNReal.ofReal (w k) • Measure.dirac (x k)) {x i}) (fun _ _ => bot_le) (mem_univ i))
  simp

theorem common_envelope {e b : ℝ} (d : Normalized p A E B) (m : Margin E B e b)
    (h : allowed p L) (inj : Function.Injective x)
    (u : ∀ i, posRow x E i ≤ U) (v : ∀ i, posRow x B i ≤ V) (i : ι) :
    variation x (response p A E B L) i ≤ Measure.sum (series U V) := by
  apply atomic_order (fun _ _ eq => inj (sub_left_inj.mp eq))
  intro j
  rw [response,of_apply,Measure.sum_apply _ (measurableSet_singleton _)]
  have t := coeff_sum d m h i j
  have z := norm_tsum_le_tsum_norm t.norm
  simp only [Real.norm_eq_abs] at z
  apply (ENNReal.ofReal_le_ofReal z).trans
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => abs_nonneg _) t.abs]
  apply ENNReal.tsum_le_tsum
  intro n
  apply (ENNReal.ofReal_le_ofReal (absolute_entry d h n i j)).trans
  apply le_trans _ ((env_order inj d.free d.bath u v n).2 i _)
  exact scalar_atom (x:=fun k => x k-x i) (w:=fun k => envelope E B n i k) j

end Marked
end
end

/-! Geometric -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

variable {U V : Measure ℝ} [IsFiniteMeasure U] [IsFiniteMeasure V] {e b : ℝ}
theorem row_finite (U V : Measure ℝ) [IsFiniteMeasure U] [IsFiniteMeasure V] (n : ℕ) :
    IsFiniteMeasure (series U V n) := by
  induction n with
  | zero => rw [series_zero]; infer_instance
  | succ n h =>
    rw [series_next]
    unfold Measure.conv
    infer_instance

theorem geometric_total (u : U univ = ENNReal.ofReal e) (v : V univ = ENNReal.ofReal b)
    (he : 0 ≤ e) (hb : 0 ≤ b) (l : e*b < 1) :
    Measure.sum (series U V) univ = ENNReal.ofReal (e/(1-e*b)) := by
  have : IsFiniteMeasure (V ∗ U) := by unfold Measure.conv; infer_instance
  have h (n : ℕ) : series U V n univ = ENNReal.ofReal (e*(e*b)^n) := by
    induction n with
    | zero => simp [series_zero,u]
    | succ n ih =>
      rw [series_next,conv_total,conv_total,ih,u,v,← ENNReal.ofReal_mul hb,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [h]
  have s := mul_nonneg he hb
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((summable_geometric_of_lt_one s l).mul_left e),tsum_mul_left,
    tsum_geometric_of_lt_one s l,div_eq_mul_inv]

omit [IsFiniteMeasure U] [IsFiniteMeasure V] in
theorem char_small (u : U univ = ENNReal.ofReal e) (v : V univ = ENNReal.ofReal b)
    (he : 0 ≤ e) (hb : 0 ≤ b) (l : e*b < 1) (s : ℝ) :
    ‖charFun V s * charFun U s‖ < 1 := by
  rw [norm_mul]
  apply lt_of_le_of_lt (mul_le_mul (norm_charFun_le _) (norm_charFun_le _)
    (norm_nonneg _) (by positivity))
  rw [Measure.real_def,Measure.real_def,v,u,ENNReal.toReal_ofReal he,
    ENNReal.toReal_ofReal hb,mul_comm]
  exact l

theorem geometric_transform (u : U univ = ENNReal.ofReal e) (v : V univ = ENNReal.ofReal b)
    (he : 0 ≤ e) (hb : 0 ≤ b) (l : e*b < 1) (s : ℝ) :
    charFun (Measure.sum (series U V)) s = charFun U s / (1-charFun V s * charFun U s) := by
  have : IsFiniteMeasure (Measure.sum (series U V)) :=
    ⟨by rw [geometric_total u v he hb l]; exact ENNReal.ofReal_lt_top⟩
  have : IsFiniteMeasure (V ∗ U) := by unfold Measure.conv; infer_instance
  have t (n : ℕ) : charFun (series U V n) s = charFun U s * (charFun V s * charFun U s)^n := by
    induction n with
    | zero => simp [series_zero]
    | succ n ih =>
      have := row_finite U V n
      rw [series_next,charFun_conv,ih,charFun_conv,pow_succ,mul_assoc]
  rw [charFun_apply_real,integral_sum_measure (char_int s)]
  simp_rw [← charFun_apply_real,t]
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (char_small u v he hb l _),div_eq_mul_inv]

end Marked
end
end

/-! MeshSeries -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

def coarseSeries (Γ : ℝ) (K : ℝ → ℝ) (δ : ℝ) :=
  Measure.sum (series (discrete δ (free (2*Γ))) (discrete δ K))

variable {Γ δ : ℝ} {K : ℝ → ℝ}
theorem free_discrete_total (a : 0 < Γ) (d : 0 < δ) :
    discrete δ (free (2*Γ)) univ = ENNReal.ofReal (eu Γ δ) := by
  have l : 0 < 2*Γ := by positivity
  rw [discrete_mass (free_profile l) d,(free_integral _ l).2,
    show 2/(2*Γ) = 1/Γ by field_simp,show free (2*Γ) 0 = 1 by simp [free],mul_one]
  rfl

theorem unweighted_total (a : 0 < Γ) (d : 0 < δ) (p : Profile K)
    (l : eu Γ δ * bu K δ < 1) :
    coarseSeries Γ K δ univ = ENNReal.ofReal (eu Γ δ / (1-eu Γ δ * bu K δ)) := by
  have := discrete_fin (free_profile (by positivity : 0 < 2*Γ)) d
  have := discrete_fin p d
  exact geometric_total (free_discrete_total a d) (discrete_mass p d) (by unfold eu; positivity)
    (add_nonneg (integral_nonneg p.nn) (mul_nonneg d.le (p.nn _))) l

theorem unweighted_limit (a : 0 < Γ) (p : Profile K) (b : (∫ t, K t) < Γ)
    (g : Grid) (s : ℝ) :
    Tendsto (fun n => charFun (coarseSeries Γ K (g.step n)) s) atTop
      (𝓝 (charFun (Measure.sum (series (dm (free (2*Γ))) (dm K))) s)) := by
  have l : 0 < 2*Γ := by positivity
  have u := free_profile l
  have := dm_finite u.int u.nn
  have := dm_finite p.int p.nn
  have r : dm (free (2*Γ)) univ = ENNReal.ofReal (1/Γ) := by
    rw [dm_total u.int u.nn,(free_integral _ l).2,show 2/(2*Γ) = 1/Γ by field_simp]
  have h : (1/Γ)*(∫ t, K t) < 1 := by
    rwa [one_div,inv_mul_lt_iff₀ a,mul_one]
  have z := dm_total p.int p.nn
  have hp : 0 ≤ ∫ t, K t := integral_nonneg p.nn
  have q := char_small r z (by positivity) hp h s
  rw [geometric_transform r z (by positivity) hp h]
  have t := discrete_char u g s
  have v := discrete_char p g s
  have ne : 1 - charFun (dm K) s * charFun (dm (free (2*Γ))) s ≠ 0 := by
    rw [sub_ne_zero]
    intro e
    rw [← e,norm_one] at q
    exact lt_irrefl _ q
  apply (t.div ((v.mul t).const_sub 1) ne).congr'
  obtain ⟨θ,lt,f⟩ := fine_margin a b g
  filter_upwards [f] with n hn
  have := discrete_fin u (g.pos n)
  have := discrete_fin p (g.pos n)
  have d := g.pos n
  exact (geometric_transform (free_discrete_total a (g.pos n)) (discrete_mass p (g.pos n))
    (by unfold eu; positivity) (add_nonneg hp (mul_nonneg (g.pos n).le (p.nn _)))
    (hn.1.trans_lt lt) s).symm

theorem uniform_series {R : Type*} [Ring R] [Algebra ℝ R]
    (a : 0 < Γ) (p : Profile K) (g : Grid) (l : ℕ)
    {c : Clock R} {A : Fin (g.edges l+1) → Fin (g.edges l+1) → R}
    (o : ∀ i j, c.ok (A i j)) (fine : eu Γ (g.step l)*bu K (g.step l) < 1)
    {L : R} (h : allowed c L) (i : Fin (g.edges l+1)) :
    variation (site g l) (response c A (freeMatrix Γ (g.step l) (site g l))
      (finiteBath g K l) L) i ≤ coarseSeries Γ K (g.step l) := by
  have d := g.pos l
  have u := free_profile (by positivity : 0 < 2*Γ)
  have := discrete_fin u d
  have := discrete_fin p d
  exact common_envelope (normalized_grid d p _ o) (margin a d p (sites g l) fine) h
    (regular_inj d (sites g l)) (sampled u d (sites g l)) (sampled p d (sites g l)) i

end Marked
end
end

/-! Mixture -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

open Finset
variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Ω → Spins n → ℝ} {q : Spins n → ℝ}

theorem recenter (p q : Spins n → ℝ) (l : ∑ a, p a = 1) (i j : Fin (n+1)) :
    av p (fun a => centered q a i * centered q a j) =
      cov p i j + (mean p i - mean q i) * (mean p j - mean q j) := by
  let a := mean p i - mean q i
  let b := mean p j - mean q j
  have e (w : Spins n) : p w * (centered q w i * centered q w j) =
      p w * (centered p w i * centered p w j) +
      (p w * centered p w i)*b + (p w * centered p w j)*a + p w*(a*b) := by
    unfold a b mean av centered
    ring
  unfold av
  rw [sum_congr rfl (fun w _ => e w)]
  simp only [sum_add_distrib,← sum_mul,centered_zero l,l,one_mul,zero_mul,add_zero]
  rfl

theorem mix_test (h : ∀ a, Integrable (fun x => F x a) μ)
    (r : ∀ a, (∫ x, F x a ∂μ) = q a) (f : Spins n → ℝ) :
    Integrable (fun x => av (F x) f) μ ∧ (∫ x, av (F x) f ∂μ) = av q f := by
  have i (a : Spins n) := (h a).mul_const (f a)
  unfold av
  refine ⟨integrable_finsetSum _ (fun a _ => i a),?_⟩
  rw [integral_finsetSum _ (fun a _ => i a)]
  simp_rw [integral_mul_const,r]

theorem total_cov (l : ∀ x, ∑ a, F x a = 1) (h : ∀ a, Integrable (fun x => F x a) μ)
    (r : ∀ a, (∫ x, F x a ∂μ) = q a) (i j : Fin (n+1))
    (u : Integrable (fun x => cov (F x) i j) μ) :
    cov q i j = (∫ x, cov (F x) i j ∂μ) +
      ∫ x, (mean (F x) i - mean q i)*(mean (F x) j - mean q j) ∂μ := by
  obtain ⟨v,w⟩ := mix_test h r (fun a => centered q a i * centered q a j)
  simp_rw [fun x => recenter (F x) q (l x) i j] at v w
  have t := v.sub u
  simp only [Pi.sub_def,add_sub_cancel_left] at t
  rw [integral_add u t] at w
  exact w.symm

end Marked
end
end

/-! Bounded -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

variable {Ω : Type} [MeasurableSpace Ω]

def tests (Ω : Type) [MeasurableSpace Ω] : Submodule ℝ (Ω → ℝ) where
  carrier := {f | Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C}
  zero_mem' := ⟨measurable_const,0,fun _ => le_of_eq (abs_zero)⟩
  add_mem' := by
    rintro f g ⟨a,c,h⟩ ⟨b,d,k⟩
    exact ⟨a.add b,c+d,fun x => (abs_add_le _ _).trans (add_le_add (h x) (k x))⟩
  smul_mem' := by
    rintro r f ⟨a,c,h⟩
    refine ⟨measurable_const.mul a,|r| *c,fun x => ?_⟩
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)

def constTest (Ω : Type) [MeasurableSpace Ω] : tests Ω :=
  ⟨fun _ => 1,measurable_const,1,fun _ => (abs_one).le⟩

theorem test_int (μ : Measure Ω) [IsFiniteMeasure μ] (f : tests Ω) :
    Integrable (fun x => f.val x) μ := by
  obtain ⟨a,c,h⟩ := f.property
  exact (integrable_const c).mono' a.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)

def expect (μ : Measure Ω) [IsProbabilityMeasure μ] : tests Ω →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x ∂μ
  map_add' f g := integral_add (test_int μ f) (test_int μ g)
  map_smul' a _f := integral_const_mul a _

def markOp (f : Ω → ℝ) (m : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Module.End ℝ (tests Ω) where
  toFun g := ⟨fun x => f x * g.val x,by
    obtain ⟨l,c,t⟩ := g.property
    refine ⟨m.mul l,c,fun x => ?_⟩
    rw [abs_mul,abs_of_nonneg (h x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h x).2).trans (t x)⟩
  map_add' := by
    intro a b
    apply Subtype.ext
    funext x
    exact mul_add _ _ _
  map_smul' := by
    intro r a
    apply Subtype.ext
    funext x
    exact mul_left_comm _ _ _

def station (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Module.End ℝ (tests Ω))
    (pos : ∀ v, 0 ≤ v → 0 ≤ T v) (unit : T (constTest Ω) = constTest Ω)
    (inv : ∀ v, expect μ (T v) = expect μ v) : Stationary (tests Ω) where
  e := constTest Ω
  positive := fun _ => zero_le_one
  μ := expect μ
  prob := by simp [expect,constTest]
  mono := fun f g h => integral_mono (test_int μ f) (test_int μ g) h
  S := T
  markov := pos
  fixed := unit
  invariant := inv

theorem operator_ok (s : Stationary (tests Ω)) {f : Ω → ℝ}
    (m : Measurable f) (h : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (posterior s).ok (markOp f m h) := by
  apply observable_valid
  intro g u
  exact ⟨fun x => mul_nonneg (h x).1 (u x),
    fun x => mul_le_of_le_one_left (u x) (h x).2⟩

end Marked
end
end

/-! SpinOps -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

open Matrix
variable {n : ℕ} {Γ δ : ℝ} {x : Fin (n+1) → ℝ}
abbrev Field (n : ℕ) := Fin (n+1) → ℝ

def fieldOf (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (u : Field n) : Field n := W.mulVec u

theorem field_meas (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) : Measurable (fieldOf W) := by
  apply measurable_pi_lambda
  intro i
  unfold fieldOf mulVec dotProduct
  fun_prop

theorem law_meas (Γ δ h : ℝ) (a : Spins n) :
    Measurable (fun g : Field n => law Γ δ h g a) := by
  unfold law prob chain fields
  fun_prop

theorem cov_meas (Γ δ h : ℝ) (i j : Fin (n+1)) :
    Measurable (fun g : Field n => cov (law Γ δ h g) i j) := by
  have u := law_meas (n:=n) Γ δ h
  unfold cov av centered
  fun_prop

variable (W : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
theorem field_cov_int (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ) (i j : Fin (n+1))
    (μ : Measure (Field n)) [IsFiniteMeasure μ] :
    Integrable (fun u => cov (law Γ δ h (fieldOf W u)) i j) μ := by
  apply (integrable_const (free (2*Γ) (x j-x i))).mono'
    ((cov_meas Γ δ h i j).comp (field_meas W)).aestronglyMeasurable
  filter_upwards with u
  have t := conditional_cov a d m (v:=fields δ h (fieldOf W u)) (fun _ _ => Real.exp_pos _) i j
  exact (Real.norm_of_nonneg t.1).le.trans t.2

def op (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ) (i j : Fin (n+1)) :=
  markOp (fun u => link Γ δ h x (fieldOf W u) i j)
    (((cov_meas Γ δ h i j).comp (field_meas W)).div_const _)
    (fun u => link_unit a d m h (fieldOf W u) i j)

theorem applied (a : 0 < Γ) (d : 0 < δ) (m : regular δ x) (h : ℝ) (i j : Fin (n+1))
    (v : tests (Field n)) (u : Field n) :
    ((insertLinks (op W a d m h) (freeMatrix Γ δ x) i j) v).val u =
      δ * cov (law Γ δ h (fieldOf W u)) i j * v.val u := by
  change δ * free (2*Γ) (x i - x j) * (link Γ δ h x (fieldOf W u) i j * v.val u) = _
  rw [show free (2*Γ) (x i-x j) = free (2*Γ) (x j-x i) by unfold free; rw [abs_sub_comm],link]
  have t : 0 < free (2*Γ) (x j-x i) := Real.exp_pos _
  field_simp

end Marked
end
end

/-! White -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked

open Finset Matrix
variable {n : ℕ}
abbrev Sq (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def eta (δ : ℝ) (a : Spins n) (i : Fin (n+1)) := Real.sqrt δ * spin a i
def source (W : Sq n) (δ : ℝ) (a : Spins n) := Wᵀ.mulVec (eta δ a)

theorem field_pair (W : Sq n) (δ : ℝ) (a : Spins n) (u : Field n) :
    ∑ i, Real.sqrt δ * fieldOf W u i * sg (a i) =
      ∑ i, source W δ a i * u i := by
  simp only [source,fieldOf,Matrix.mulVec,dotProduct,transpose_apply,eta,spin,sg,
    Finset.mul_sum,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem source_sq {δ : ℝ} (d : 0 < δ) (x : Field n) (K : ℝ → ℝ) (W : Sq n)
    (f : W * Wᵀ = bathMatrix x δ K) (a : Spins n) :
    ∑ i, (source W δ a i)^2/2 =
      δ^2/2 * ∑ i, ∑ j, spin a i * K (x i-x j) * spin a j := by
  have e : dotProduct (source W δ a) (source W δ a) =
      dotProduct (eta δ a) ((bathMatrix x δ K).mulVec (eta δ a)) := by
    rw [← f,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]
    rfl
  simp only [dotProduct,source] at e
  simp_rw [sq (source W δ a _)]
  rw [← sum_div]
  unfold source
  rw [e]
  simp only [mulVec,dotProduct,bathMatrix,of_apply,eta,Finset.mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  linear_combination (δ*spin a i*K (x i-x j)*spin a j/2) * Real.sq_sqrt d.le

theorem field_tilt (Γ δ h : ℝ) (W : Sq n) (a : Spins n) (u : Field n) :
    chain (rho Γ δ) (fields δ h (fieldOf W u)) a =
    chain (rho Γ δ) (fields δ h 0) a * Real.exp (∑ i, source W δ a i * u i) := by
  rw [← field_pair]
  unfold chain fields
  simp only [Pi.zero_apply,mul_zero,add_zero,add_mul,Real.exp_add,prod_mul_distrib,Real.exp_sum,mul_assoc]

theorem bath_tilt (Γ h : ℝ) {δ : ℝ} (d : 0 < δ) (x : Field n) (K : ℝ → ℝ)
    (W : Sq n) (f : W * Wᵀ = bathMatrix x δ K) (a : Spins n) :
    chain (rho Γ δ) (fields δ h 0) a * Real.exp (∑ i, (source W δ a i)^2/2) =
      weight Γ δ h K x a := by
  rw [source_sq d x K W f,← no_bath_weight Γ δ h x]
  simp [weight,zeroBath,Real.exp_add,mul_assoc]

end Marked
end
end

#print Marked.Clock
#print Marked.Stationary
#print Marked.Normalized
#print Marked.Margin
#print Marked.Profile
#check Marked.tail_next
#print axioms Marked.tail_next
#check Marked.block_valid
#print axioms Marked.block_valid
#check Marked.signed_blocks
#print axioms Marked.signed_blocks
#check Marked.observable_valid
#print axioms Marked.observable_valid
#check Marked.centered_clock
#print axioms Marked.centered_clock
#check Marked.front_eq
#print axioms Marked.front_eq
#check Marked.plain_valid
#print axioms Marked.plain_valid
#check Marked.path_bound
#print axioms Marked.path_bound
#check Marked.past_extend
#print axioms Marked.past_extend
#check Marked.cut_pairs
#print axioms Marked.cut_pairs
#check Marked.term_step
#print axioms Marked.term_step
#check Marked.env_step
#print axioms Marked.env_step
#check Marked.prefixed_entry
#print axioms Marked.prefixed_entry
#check Marked.absolute_entry
#print axioms Marked.absolute_entry
#check Marked.powers
#print axioms Marked.powers
#check Marked.projected
#print axioms Marked.projected
#check Marked.split_order
#print axioms Marked.split_order
#check Marked.row_order
#print axioms Marked.row_order
#check Marked.coeff_row
#print axioms Marked.coeff_row
#check Marked.coeff_sum
#print axioms Marked.coeff_sum
#check Marked.total_row
#print axioms Marked.total_row
#check Marked.cauchy
#print axioms Marked.cauchy
#check Marked.matrix_cauchy
#print axioms Marked.matrix_cauchy
#check Marked.signed_renewal
#print axioms Marked.signed_renewal
#check Marked.step_pos
#print axioms Marked.step_pos
#check Marked.chain_pos
#print axioms Marked.chain_pos
#check Marked.chain_prob
#print axioms Marked.chain_prob
#check Marked.mean_le
#print axioms Marked.mean_le
#check Marked.cov_self
#print axioms Marked.cov_self
#check Marked.third_repeat
#print axioms Marked.third_repeat
#check Marked.part_pos
#print axioms Marked.part_pos
#check Marked.affine
#print axioms Marked.affine
#check Marked.reduce_pos
#print axioms Marked.reduce_pos
#check Marked.cons_weight
#print axioms Marked.cons_weight
#check Marked.reduce_weight
#print axioms Marked.reduce_weight
#check Marked.split_spins
#print axioms Marked.split_spins
#check Marked.tail_weight
#print axioms Marked.tail_weight
#check Marked.partition_tail
#print axioms Marked.partition_tail
#check Marked.marginal
#print axioms Marked.marginal
#check Marked.tilted
#print axioms Marked.tilted
#check Marked.mean_tail
#print axioms Marked.mean_tail
#check Marked.center_tail
#print axioms Marked.center_tail
#check Marked.regress
#print axioms Marked.regress
#check Marked.cov_tail
#print axioms Marked.cov_tail
#check Marked.third_tail
#print axioms Marked.third_tail
#check Marked.slopes
#print axioms Marked.slopes
#check Marked.variance_unit
#print axioms Marked.variance_unit
#check Marked.chain_cov
#print axioms Marked.chain_cov
#check Marked.chain_third
#print axioms Marked.chain_third
#check Marked.kick_zero
#print axioms Marked.kick_zero
#check Marked.score
#print axioms Marked.score
#check Marked.centered_zero
#print axioms Marked.centered_zero
#check Marked.third_deriv
#print axioms Marked.third_deriv
#check Marked.sites
#print axioms Marked.sites
#check Marked.ordered
#print axioms Marked.ordered
#check Marked.rho_range
#print axioms Marked.rho_range
#check Marked.rho_free
#print axioms Marked.rho_free
#check Marked.cov_symm
#print axioms Marked.cov_symm
#check Marked.third_swap
#print axioms Marked.third_swap
#check Marked.third_right
#print axioms Marked.third_right
#check Marked.conditional_cov
#print axioms Marked.conditional_cov
#check Marked.mark_symm
#print axioms Marked.mark_symm
#check Marked.free_third
#print axioms Marked.free_third
#check Marked.shift_weight
#print axioms Marked.shift_weight
#check Marked.shift_law
#print axioms Marked.shift_law
#check Marked.link_unit
#print axioms Marked.link_unit
#check Marked.normalized_mark
#print axioms Marked.normalized_mark
#check Marked.free_profile
#print axioms Marked.free_profile
#check Marked.bath_profile
#print axioms Marked.bath_profile
#check Marked.snap_meas
#print axioms Marked.snap_meas
#check Marked.snap_distance
#print axioms Marked.snap_distance
#check Marked.discrete_mass
#print axioms Marked.discrete_mass
#check Marked.discrete_fin
#print axioms Marked.discrete_fin
#check Marked.cell_bound
#print axioms Marked.cell_bound
#check Marked.single_bound
#print axioms Marked.single_bound
#check Marked.atomic_order
#print axioms Marked.atomic_order
#check Marked.translated_order
#print axioms Marked.translated_order
#check Marked.row_mass
#print axioms Marked.row_mass
#check Marked.snap_limit
#print axioms Marked.snap_limit
#check Marked.snap_char
#print axioms Marked.snap_char
#check Marked.discrete_char
#print axioms Marked.discrete_char
#check Marked.zero_spectral
#print axioms Marked.zero_spectral
#check Marked.record_length
#print axioms Marked.record_length
#check Marked.record_local
#print axioms Marked.record_local
#check Marked.base_charge
#print axioms Marked.base_charge
#check Marked.charge_sum
#print axioms Marked.charge_sum
#check Marked.no_bath_weight
#print axioms Marked.no_bath_weight
#check Marked.no_bath_law
#print axioms Marked.no_bath_law
#check Marked.no_bath_proper
#print axioms Marked.no_bath_proper
#check Marked.free_variation
#print axioms Marked.free_variation
#check Marked.marked_zero
#print axioms Marked.marked_zero
#check Marked.margin
#print axioms Marked.margin
#check Marked.fine_margin
#print axioms Marked.fine_margin
#check Marked.normalized_grid
#print axioms Marked.normalized_grid
#check Marked.grid_identify
#print axioms Marked.grid_identify
#check Marked.compose_row
#print axioms Marked.compose_row
#check Marked.regular_inj
#print axioms Marked.regular_inj
#check Marked.sampled
#print axioms Marked.sampled
#check Marked.env_order
#print axioms Marked.env_order
#check Marked.scalar_atom
#print axioms Marked.scalar_atom
#check Marked.common_envelope
#print axioms Marked.common_envelope
#check Marked.row_finite
#print axioms Marked.row_finite
#check Marked.geometric_total
#print axioms Marked.geometric_total
#check Marked.char_small
#print axioms Marked.char_small
#check Marked.geometric_transform
#print axioms Marked.geometric_transform
#check Marked.free_discrete_total
#print axioms Marked.free_discrete_total
#check Marked.unweighted_total
#print axioms Marked.unweighted_total
#check Marked.unweighted_limit
#print axioms Marked.unweighted_limit
#check Marked.uniform_series
#print axioms Marked.uniform_series
#check Marked.recenter
#print axioms Marked.recenter
#check Marked.mix_test
#print axioms Marked.mix_test
#check Marked.total_cov
#print axioms Marked.total_cov
#check Marked.test_int
#print axioms Marked.test_int
#check Marked.operator_ok
#print axioms Marked.operator_ok
#check Marked.field_meas
#print axioms Marked.field_meas
#check Marked.law_meas
#print axioms Marked.law_meas
#check Marked.cov_meas
#print axioms Marked.cov_meas
#check Marked.field_cov_int
#print axioms Marked.field_cov_int
#check Marked.applied
#print axioms Marked.applied
#check Marked.field_pair
#print axioms Marked.field_pair
#check Marked.source_sq
#print axioms Marked.source_sq
#check Marked.field_tilt
#print axioms Marked.field_tilt
#check Marked.bath_tilt
#print axioms Marked.bath_tilt
