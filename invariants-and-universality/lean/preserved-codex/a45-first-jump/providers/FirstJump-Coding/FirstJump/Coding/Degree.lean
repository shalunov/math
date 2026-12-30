import FirstJump.Coding.Tapes
import IUYuFiniteArithmetic

/-! Two actual Turing reductions. The upper bound codes the continuous
map by a single oracle of prefix decisions. The lower bound searches
for the unique marked cell and does not need that oracle. -/
open InvariantsUniversality.JPCube (exists_prefix)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.MissingMass (join split split_join join_split split_continuous)
open InvariantsUniversality.Chapter8.DegreeObstructions
  (ActualTuringLe tapeNat tapeOracle actualDegree actualDegree_eq_iff)
open InvariantsUniversality.InvariantChoice.FiniteSlices (ActualTotalRecursiveIn)
open InvariantsUniversality.Chapter8.YuRawCone8114
  (join_upper join_projects least_witness_recursive)
open scoped Classical
noncomputable section
namespace FirstJump.Coding

private def prefixCode (x : Tape) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.pair (tapeNat x n) (prefixCode x n)

private theorem prefix_eq {x y : Tape} {n : ℕ} (h : prefixCode x n = prefixCode y n) :
    Agree n x y := by
  induction n with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    rw [prefixCode, prefixCode, Nat.pair_eq_pair] at h
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|lt
    · have h' := h.1
      unfold tapeNat at h'
      cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at h' ⊢
    · exact ih h.2 i lt

private theorem prefix_recursive {x y : Tape} (h : ActualTuringLe x y) {m : ℕ → ℕ}
    (hm : ActualTotalRecursiveIn (tapeOracle y) m) :
    ActualTotalRecursiveIn (tapeOracle y) (fun i => prefixCode x (m i)) :=
  InvariantsUniversality.Chapter8.YuRawCone8114.Numerical.loop
    (fun _ k => prefixCode x k) (fun _ k z => Nat.pair (tapeNat x k) z)
    .zero (.pair (.comp h (.comp .left .right)) (.comp .right .right))
    (fun _ _ => rfl) .id hm

/-- A row asks whether a prefix forces parameter `k`'s right component
as the specified output. The left component is the prefix length. -/
private def table (F : Tape → Tape) : Tape := fun p =>
  decide (¬∀ z : Tape,
    prefixCode z p.unpair.2.unpair.1.unpair.1 = p.unpair.2.unpair.2 →
    tapeNat (F z) p.unpair.1 = p.unpair.2.unpair.1.unpair.2)

private def test (F : Tape → Tape) (x : Tape) (n k : ℕ) :=
  tapeNat (table F) (Nat.pair n (Nat.pair k (prefixCode x k.unpair.1)))

private theorem test_zero (F : Tape → Tape) (x : Tape) (n k : ℕ) :
    test F x n k = 0 ↔ ∀ z, prefixCode z k.unpair.1 = prefixCode x k.unpair.1 →
      tapeNat (F z) n = k.unpair.2 := by
  simp [test, tapeNat, table, Bool.toNat_eq_zero]

private theorem test_live {F : Tape → Tape} (hc : Continuous F) (x : Tape) (n : ℕ) :
    ∃ k, test F x n k = 0 := by
  have ho : IsOpen {z | F z n = F x n} :=
    (isOpen_discrete {F x n}).preimage ((continuous_apply n).comp hc)
  obtain ⟨m, _, sub⟩ := exists_prefix ho (x := x) rfl 0
  refine ⟨Nat.pair m (tapeNat (F x) n), (test_zero _ _ _ _).mpr ?_⟩
  simp only [Nat.unpair_pair]
  intro z h
  exact congrArg Bool.toNat (show F z n = F x n from
    sub (PiNat.mem_cylinder_iff.mpr (prefix_eq h)))

/-- A single oracle suffices for the values of a continuous operator
on all tapes computable from the surrounding oracle. -/
theorem continuous_operator {F : Tape → Tape} (hc : Continuous F) :
    ∃ b : Tape, ∀ x y, ActualTuringLe b y → ActualTuringLe x y → ActualTuringLe (F x) y := by
  refine ⟨table F, fun x y hb hx => ?_⟩
  have hr : ActualTotalRecursiveIn (tapeOracle y)
      (fun p => test F x p.unpair.1 p.unpair.2) :=
    .comp hb (.pair .left (.pair .right (prefix_recursive hx (.comp .left .right))))
  have hf := least_witness_recursive (test F x) hr (test_live hc x)
  have eq : tapeNat (F x) = fun n => (Nat.find (test_live hc x n)).unpair.2 := by
    funext n
    exact (test_zero _ _ _ _).mp (Nat.find_spec (test_live hc x n)) x rfl
  change ActualTotalRecursiveIn (tapeOracle y) (tapeNat (F x))
  rw [eq]
  exact .comp .right hf

/-- Decoding is total on every code, with no assumption of a high base. -/
theorem decode (S : Schedule) (p : Tape × Tape) : ActualTuringLe p.1 (limit S p) := by
  let T := fun d k => 1 - tapeNat (limit S p) (Nat.pair d k)
  have hz (d k) : T d k = 0 ↔ k = mark S d p := by
    rw [← limit_pair]
    unfold T tapeNat
    cases limit S p (Nat.pair d k) <;> decide
  have live (d) : ∃ k, T d k = 0 := ⟨_, (hz d _).mpr rfl⟩
  have hr : ActualTotalRecursiveIn (tapeOracle (limit S p))
      (fun q => T q.unpair.1 q.unpair.2) := by
    simp only [T, Nat.pair_unpair]
    exact .diff (.const 1) (ActualTuringLe.refl _)
  have hf := least_witness_recursive T hr live
  have eq : tapeNat p.1 = fun d => (Nat.find (live d)).unpair.2 := by
    funext d
    rw [(hz d _).mp (Nat.find_spec (live d)), mark, Nat.unpair_pair]
    rfl
  change ActualTotalRecursiveIn (tapeOracle (limit S p)) (tapeNat p.1)
  rw [eq]
  exact .comp .right hf

theorem join_le_v (S : Schedule) (x R : Tape) :
    ActualTuringLe (join (x,R)) (v S x R) := by
  let r := (split R).1
  let t := (split R).2
  have dec : ActualTuringLe (join (join (x,r),t)) (v S x R) := decode S (input x R)
  have h₁ := ActualTuringLe.trans (join_projects _ _).1 dec
  have h₂ := ActualTuringLe.trans (join_projects _ _).2 dec
  have hx := ActualTuringLe.trans (join_projects _ _).1 h₁
  have hr := ActualTuringLe.trans (join_projects _ _).2 h₁
  have hR : ActualTuringLe (join (r,t)) (v S x R) := join_upper hr h₂
  rw [show join (r,t) = R from join_split R] at hR
  exact join_upper hx hR

theorem degree (S : Schedule) :
    ∃ b : Tape, ∀ x, ActualTuringLe b x → ∀ R,
      actualDegree (v S x R) = actualDegree (join (x,R)) := by
  let F := fun z => v S (split z).1 (split z).2
  have hc : Continuous F := (continuous_v S).comp split_continuous
  obtain ⟨b, hb⟩ := continuous_operator hc
  refine ⟨b, fun x hx R => (actualDegree_eq_iff _ _).mpr ⟨?_, join_le_v S x R⟩⟩
  have h := hb (join (x,R)) (join (x,R)) (hx.trans (join_projects x R).1)
    (ActualTuringLe.refl _)
  simpa only [F, split_join] using h

end FirstJump.Coding
