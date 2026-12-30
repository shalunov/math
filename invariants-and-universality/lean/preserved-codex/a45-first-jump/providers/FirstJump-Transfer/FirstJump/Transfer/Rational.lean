import FirstJump.Transfer.Windows
import IUYuRecordCheck

/-! Nonnegative rational names.  Both components are computed by Chapter 8
oracle programs.  Positive denominators need no normalization. -/
namespace FirstJump.Transfer
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
noncomputable section
open scoped Classical

local notation "R" => ActualTotalRecursiveIn
def RC (O : Set (ℕ →. ℕ)) (f : ℕ → ℝ) : Prop :=
  ∃ u d : ℕ → ℕ, R O u ∧ R O d ∧ (∀ i, 0 < d i) ∧ ∀ i, f i = (u i : ℝ) / d i

variable {O : Set (ℕ →. ℕ)} {f g : ℕ → ℝ} {u d : ℕ → ℕ} {y z : Tape}

theorem RC.raise (hf : RC (tapeOracle y) f) (h : ActualTuringLe y z) :
    RC (tapeOracle z) f := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  exact ⟨p,q,recursive_oracle_mono h hp,recursive_oracle_mono h hq,h1,h2⟩

theorem RC.reindex (hf : RC O f) (hu : R O u) : RC O (fun i => f (u i)) := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  exact ⟨_,_,hp.comp hu,hq.comp hu,fun _ => h1 _,fun _ => h2 _⟩

theorem RC.congr (hf : RC O f) (e : ∀ i, f i = g i) : RC O g := (funext e) ▸ hf

theorem RC.nat (hu : R O u) : RC O (fun i => (u i : ℝ)) :=
  ⟨u,fun _ => 1,hu,.const 1,by simp,by simp⟩

theorem RC.zero : RC O (fun _ => 0) := ⟨_,_,.zero,.const 1,by simp,by simp⟩
theorem RC.one : RC O (fun _ => 1) := ⟨_,_,.const 1,.const 1,by simp,by simp⟩

theorem RC.code (hu : R O u) : RC O (fun i => rat (u i)) :=
  ⟨_,_,projL hu,(projR hu).sum (.const 1),by simp,by simp [rat]⟩

theorem RC.name (hf : RC O f) : ∃ u, R O u ∧ ∀ i, f i = rat (u i) := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  refine ⟨_,hp.pair (hq.diff (.const 1)),fun i => ?_⟩
  simp only [rat,Nat.unpair_pair,h2]
  rw [← Nat.cast_add_one,Nat.sub_add_cancel (h1 i)]

theorem RC.compare (hf : RC O f) (hg : RC O g) : Check O (fun i => f i < g i) := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  obtain ⟨r,s,hr,hs,g1,g2⟩ := hg
  apply (Check.lt (product hp hs) (product hr hq)).congr
  intro i
  rw [h2,g2,div_lt_div_iff₀ (by exact_mod_cast h1 i) (by exact_mod_cast g1 i)]
  norm_cast

theorem RC.le (hf : RC O f) (hg : RC O g) : Check O (fun i => f i ≤ g i) :=
  (hg.compare hf).not.congr (fun _ => not_lt)

theorem RC.add (hf : RC O f) (hg : RC O g) : RC O (fun i => f i + g i) := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  obtain ⟨r,s,hr,hs,g1,g2⟩ := hg
  refine ⟨_,_,(product hp hs).sum (product hr hq),product hq hs,
    fun i => Nat.mul_pos (h1 i) (g1 i),fun i => ?_⟩
  dsimp only
  rw [h2,g2]
  have a : 0 < (q i:ℝ) := by exact_mod_cast h1 i
  have b : 0 < (s i:ℝ) := by exact_mod_cast g1 i
  push_cast
  field_simp

theorem RC.mul (hf : RC O f) (hg : RC O g) : RC O (fun i => f i * g i) := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  obtain ⟨r,s,hr,hs,g1,g2⟩ := hg
  refine ⟨_,_,product hp hr,product hq hs,
    fun i => Nat.mul_pos (h1 i) (g1 i),fun i => ?_⟩
  dsimp only
  rw [h2,g2,div_mul_div_comm]
  push_cast
  rfl

theorem RC.inv (hf : RC O f) : RC O (fun i => (f i)⁻¹) := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  have d := Check.eq hp (ActualTotalRecursiveIn.zero)
  refine ⟨_,_,d.branch .zero hq,d.branch (.const 1) hp,fun i => ?_,fun i => ?_⟩
  · by_cases h : p i = 0
    · simp [h]
    · simp [h,Nat.pos_of_ne_zero h]
  · by_cases h : p i = 0 <;> simp [h2,h]

theorem RC.div (hf : RC O f) (hg : RC O g) : RC O (fun i => f i / g i) :=
  (hf.mul hg.inv).congr fun _ => (div_eq_mul_inv _ _).symm

theorem RC.branch {P : ℕ → Prop} (hp : Check O P) (hf : RC O f) (hg : RC O g) :
    RC O (fun i => if P i then f i else g i) := by
  obtain ⟨p,q,hu,hq,h1,h2⟩ := hf
  obtain ⟨r,s,hr,hs,g1,g2⟩ := hg
  refine ⟨_,_,hp.branch hu hr,hp.branch hq hs,fun i => ?_,fun i => ?_⟩
  · by_cases h : P i <;> simp [h,h1 i,g1 i]
  · by_cases h : P i <;> simp [h,h2,g2]

theorem RC.max (hf : RC O f) (hg : RC O g) : RC O (fun i => Max.max (f i) (g i)) :=
  (RC.branch (hf.le hg) hg hf).congr (fun i => by
    by_cases h : f i ≤ g i
    · simp [h]
    · simp [h,max_eq_left (le_of_not_ge h)])

theorem RC.sub (hf : RC O f) (hg : RC O g) (h : ∀ i, g i ≤ f i) :
    RC O (fun i => f i - g i) := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  obtain ⟨r,s,hr,hs,g1,g2⟩ := hg
  refine ⟨_,_,(product hp hs).diff (product hr hq),product hq hs,
    fun i => Nat.mul_pos (h1 i) (g1 i),fun i => ?_⟩
  have a : 0 < (q i:ℝ) := by exact_mod_cast h1 i
  have b : 0 < (s i:ℝ) := by exact_mod_cast g1 i
  have hi := h i
  rw [h2,g2,div_le_div_iff₀ b a] at hi
  have hle : r i * q i ≤ p i * s i := by exact_mod_cast hi
  dsimp only
  rw [h2,g2,Nat.cast_sub hle]
  push_cast
  field_simp

theorem RC.cut (hf : RC O f) (hg : RC O g) : RC O (fun i => Max.max (f i - g i) 0) :=
  ((hf.max hg).sub hg (fun _ => le_max_right _ _)).congr fun _ => by
    rw [← max_sub_sub_right,sub_self]

theorem RC.pow2 (hu : R O u) : RC O (fun i => (2:ℝ)^(u i)) :=
  (RC.nat (twoPow hu)).congr (by intro i; push_cast; rfl)

theorem RC.irr {β : ℝ} (hf : RC O f) (hb : Irrational β) (i : ℕ) : f i ≠ β := by
  obtain ⟨p,q,hp,hq,h1,h2⟩ := hf
  intro e
  apply hb
  refine ⟨(p i : ℚ) / q i, ?_⟩
  rw [← e,h2]
  push_cast
  rfl

private def iterateName (step : ℕ → ℕ → ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => Nat.pair 0 0
  | n+1 => step k n (iterateName step k n)

theorem RC.nodes {a b : ℕ → ℝ} {α : ℝ} (ha : RC O a) (hb : RC O b)
    (ap : Approx a α) (hk : R O u) (hn : R O d) :
    RC O (fun i => Transfer.nodes a b (2^(u i)) (d i)) := by
  have ht : RC O (fun p : ℕ => Max.max (rat p.unpair.2.unpair.2) (b p.unpair.2.unpair.1) +
      (a (p.unpair.2.unpair.1 + 1) - a p.unpair.2.unpair.1) / 2^p.unpair.1) :=
    ((RC.code (projR .right)).max (hb.reindex (projL .right))).add
      (((ha.reindex ((projL .right).sum (.const 1))).sub (ha.reindex (projL .right))
        (fun _ => ap.inc (Nat.le_succ _))).div (RC.pow2 .left))
  obtain ⟨w,hw,ew⟩ := ht.name
  let step (k n m : ℕ) := w (Nat.pair k (Nat.pair n m))
  have e (k n : ℕ) : Transfer.nodes a b (2^k) n = rat (iterateName step k n) := by
    induction n with
    | zero => simp [Transfer.nodes,iterateName,rat]
    | succ n ih =>
      rw [Transfer.nodes,ih,iterateName]
      simpa only [Nat.unpair_pair] using ew (Nat.pair k (Nat.pair n (iterateName step k n)))
  have recN := loop (iterateName step) step (.const (Nat.pair 0 0))
    (by simpa only [step,Nat.pair_unpair] using hw) (fun _ _ => rfl) hk hn
  exact (RC.code recN).congr (fun i => (e (u i) (d i)).symm)

end
end FirstJump.Transfer
