import JumpFuse
import JumpTags

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

variable {L : Type} (e : ℕ ≃ (L × ℕ) × ℕ)

def bits (k : ℕ) (x : CellBase L) (i : Fin k) : Bool := x (e i).1 (e i).2

def forceBits {k : ℕ} (w : Fin k → Bool) (x : CellBase L) : CellBase L :=
  fun c b => if h : e.symm (c,b) < k then w ⟨_,h⟩ else x c b

theorem force_read {k : ℕ} (w : Fin k → Bool) (x : CellBase L) (i : ℕ) (hi : i < k) :
    forceBits e w x (e i).1 (e i).2 = w ⟨i,hi⟩ := by
  simp [forceBits,hi]

theorem force_self (k : ℕ) (x : CellBase L) : forceBits e (bits e k x) x = x := by
  funext c b
  unfold forceBits
  split
  · simp only [bits,e.apply_symm_apply]
  · rfl

theorem force_same {k : ℕ} (w : Fin k → Bool) (x : CellBase L) :
    sameP (forceBits e w x) x := by
  intro j
  refine (finite_range (fun i : Fin k => (e i).1.2)).subset ?_
  intro m hm
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hm
  by_cases h : e.symm ((j,m),b) < k
  · exact ⟨⟨_,h⟩,by simp⟩
  · exact (hb (dite_eq_right h)).elim

abbrev Jobs (k : ℕ → ℕ) := Σ n, Fin (k n) → Bool

theorem live_finite {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (n : ℕ) :
    Finite {j : Jobs k // k j.1 ≤ n} := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hk.eventually (eventually_ge_atTop (n+1)))
  apply Set.finite_coe_iff.2
  let S (i : ℕ) := range (@Sigma.mk ℕ (fun a => Fin (k a) → Bool) i)
  refine ((finite_lt_nat M).biUnion (t := S) fun i _ => finite_range _).subset ?_
  rintro ⟨i,w⟩ (hi : k i ≤ n)
  have h : i < M := lt_of_not_ge fun h => Nat.not_succ_le_self n ((hM i h).trans hi)
  exact mem_iUnion.2 ⟨i,mem_iUnion.2 ⟨h,mem_range_self w⟩⟩

theorem scheduling {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun i => Nat.log 2 (m i)) atTop atTop := by
  refine tendsto_atTop.2 fun n => ?_
  filter_upwards [hm.eventually (eventually_ge_atTop (2^n))] with i h
  exact (Nat.log_pow (by decide : 1 < 2) n).symm.trans_le (Nat.log_monotone h)

/-- A single copy and a limit in each component on each prescribed
cylinder. The index type includes every field, with no finite cutoff. -/
theorem tagged_limits {J : Set ℕ} (hJ : J = {0} ∨ J = univ)
    (u : ℕ ≃ (J × ℕ) × ℕ) (F : ℕ → Field J)
    {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ r, Copy r ∧ ∀ i, ∀ w : Fin (k i) → Bool, ∃ y, ∀ x,
      (r (forceBits u w x),y) ∈ (F i).R := by
  let _ : MeasurableSpace (Total F) := borel _
  let _ : BorelSpace (Total F) := ⟨rfl⟩
  obtain ⟨W,hW,hR⟩ := analytic_closed_projection (total_analytic F)
  let _ := upgradeIsCompletelyMetrizable (Total F)
  let a : Plan u (Total F) (Jobs k) := {
    I := totalIdeal F
    ideal := total_ideal F
    inv := total_inv F
    ccc := total_ccc F
    test := total_test F
    W := W
    closed := hW
    start := fun j => k j.1
    finite := live_finite hk
    tag := fun j => tag F j.1
    clopen := fun j => isClopen_range_sigmaMk (X := fun i => (F i).Y) (i := j.1)
    positive := fun j x => by rw [hR]; exact tag_positive F j.1 x
    route := fun j => forceBits u j.2
    fixed := fun j x y i hi => (force_read u j.2 x i hi).trans (force_read u j.2 y i hi).symm
  }
  obtain ⟨r,hr,h⟩ := fuse hJ a
  refine ⟨r,hr,fun i w => ?_⟩
  obtain ⟨y,⟨v,rfl⟩,hv⟩ := h ⟨i,w⟩
  refine ⟨v,fun x => total_read F _ i v ?_⟩
  rw [← hR]
  exact hv x

end InvariantsUniversality.LeastSupports.IdealJumpPortable
