import PowerStep1794

/-! Successor steps on the original natural ordinal and bounded histories for finite iteration. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Ordinary.Total
open Cardinal EastonBV EastonBV.Name
universe u
variable {V C R g a b x y z : Obj.{u}}

variable {K M Q J D E F H S T W Y Z i j p q r s t f h : Obj.{u}}

def SuccTest (a b : Obj.{u}) := a ∈ b ∧ ∀ x ∈ b, x ∈ a ∨ x.Equiv a

theorem tick_inj {n m : ℕ} (e : (tick.{u} n).Equiv (tick.{u} m)) : n = m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (tick_ne n m h e).elim
  · exact h
  · exact (tick_ne m n h e.symm).elim

theorem tick_compare {n m : ℕ} (h : tick.{u} n ∈ tick m) : n < m := by
  rcases lt_trichotomy n m with t|t|t
  · exact t
  · subst m
    exact (PSet.mem_wf.irrefl.irrefl _ h).elim
  · exact (PSet.mem_wf.irrefl.irrefl _ ((omega_ord.element (tick_in _)).trans (tick_lt _ _ t) h)).elim

theorem tick_step (n : ℕ) : SuccTest (tick.{u} n) (tick (n+1)) := by
  refine ⟨tick_lt _ _ (by omega),fun x hx => ?_⟩
  obtain ⟨i,e⟩ := (ticks _).mp (omega_ord.trans (tick_in _) hx)
  have h := tick_compare ((PSet.Mem.congr_left e).mp hx)
  rcases lt_or_eq_of_le (show i ≤ n by omega) with m|m
  · exact .inl ((PSet.Mem.congr_left e).mpr (tick_lt _ _ m))
  · exact .inr (m ▸ e)

theorem SuccTest.at_tick {n : ℕ} (h : SuccTest (tick n) y) (hy : y ∈ omegaCode) :
    y.Equiv (tick.{u} (n+1)) := by
  obtain ⟨i,e⟩ := (ticks _).mp hy
  have t := tick_compare ((PSet.Mem.congr_right e).mp h.1)
  by_cases r : i = n+1
  · exact r ▸ e
  have m := (PSet.Mem.congr_right e).mpr (tick_lt (n+1) i (by omega))
  rcases h.2 _ m with a|a
  · have := tick_compare a
    omega
  · have := tick_inj a
    omega

def History (K M G Z n : Obj.{u}) :=
  SingleOn omegaCode K Z ∧ pairSet (tick 0) M ∈ Z ∧
    ∀ i ∈ n, ∃ j ∈ omegaCode, SuccTest i j ∧ ∃ x ∈ K, ∃ y ∈ K,
      pairSet i x ∈ Z ∧ pairSet j y ∈ Z ∧ pairSet x y ∈ G

end IU1794.Extension.Internal.Ordinary.Total
end
