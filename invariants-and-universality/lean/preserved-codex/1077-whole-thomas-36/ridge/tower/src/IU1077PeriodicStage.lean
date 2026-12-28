import IU1077PrimeLimit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Filling
noncomputable section
open Function Subgroup Set

open Alphabet
variable {L : Stage} (h : Eligible L)

/-- Actual infinite periodic quotient with ICC, property (T), and
only self-normalizing odd prime cyclic nontrivial finite subgroups.
An arbitrary finite protected set can be prescribed in advance. -/
theorem periodic_stage (r : Reached L) {S : Set Seed} (hs : S.Finite) :
    ∃ M : Stage, L.N ≤ M.N ∧ keeps L M S ∧ Infinite M.Q ∧ icc M.Q ∧
      Kazhdan M.Q ∧ (∀ x : M.Q, IsOfFinOrder x) ∧
      (∀ x : M.Q, x ≠ 1 → PrimeOrbit x) ∧ PrimeFinite M := by
  obtain ⟨e,_,_,he,_⟩ := seedWords.enumerate
  let F : Frame := ⟨L,r,S,hs⟩
  let A := powersTower F e
  let M : Stage := ⟨A.total,A.totalNormal⟩
  have held := power_tests F e
  have ready (i) : Eligible (row F e i) := (runs F e i).attained.ready
  have inf : Infinite A.Limit := A.limit_infinite e held (fun i => (ready i).infinite)
  have ic : icc A.Limit := A.limit_icc e held (fun i => (ready i).conjugates) he
  have ax : ∀ x : M.Q, x ≠ 1 → PrimeOrbit x := by
    apply limit_orbits A ready
    intro u
    obtain ⟨i,rfl⟩ := he u
    exact ⟨i+1,(row_step F e i).2.2.1⟩
  refine ⟨M,fun _ hg => ⟨0,hg⟩,?_,inf,ic,stage_property M,power_period F e he,ax,
    mixed_finite (L := M) (fun x nx _ => ax x nx)⟩
  intro x hx y hy t
  exact power_keeps F e 0 ⟨x,Or.inl hx,rfl⟩ ⟨y,Or.inl hy,rfl⟩ t

theorem periodic_seed (R B : ℕ) :
    ∃ M : Stage, keeps origin M (seedWords.ball R) ∧ Infinite M.Q ∧ icc M.Q ∧
      Kazhdan M.Q ∧ (∀ x : M.Q, IsOfFinOrder x) ∧
      (∀ x : M.Q, x ≠ 1 → PrimeOrbit x) ∧ PrimeFinite M ∧
      B < orderOf (M.π testWord) := by
  let n := R + testRadius B
  obtain ⟨M,_,k,inf,ic,ka,ft,ax,pr⟩ := periodic_stage .start (seedWords.ball_finite n)
  have keep : keeps origin M (seedWords.ball R) :=
    fun _ hx _ hy => k _ (seedWords.mono (Nat.le_add_right ..) hx) _
      (seedWords.mono (Nat.le_add_right ..) hy)
  refine ⟨M,keep,inf,ic,ka,ft,ax,pr,?_⟩
  by_contra! small
  have h (i : ℕ) (l : i ≤ B+1) : testWord^i ∈ seedWords.ball n := by
    have t := seedWords.d_le.mp ((Development.Radial.word_pow testWord i).trans (Nat.mul_le_mul_right _ l))
    apply seedWords.mono (Nat.le_add_left ..)
    simp only [inv_one,one_mul] at t
    exact t
  have eq := origin_inj (k _ (h _ (show orderOf (M.π testWord) ≤ B+1 by omega))
    _ (h 0 (by omega)) (by rw [pow_zero,map_pow,map_one,pow_orderOf_eq_one]))
  exact (ft _).orderOf_pos.ne' (Development.Straight.unbounded false eq)

end
end IU1077.Cap.Filling
