import IU1643Names

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

def GCH := ∀ c : Cardinal.{0}, ℵ₀ ≤ c → 2 ^ c = succ c

theorem size_order : #P = succ ℵ₁ := by
  have hi : ℵ₀ ≤ #I := (aleph0_lt_aleph_one.le.trans (le_succ _)).trans_eq (label_card _).symm
  have : Infinite I := aleph0_le_mk_iff.mp hi
  let e (c : Cell) := (c.stem,c.guards)
  have inj : Function.Injective e := by
    rintro ⟨a,b⟩ ⟨x,y⟩ h
    exact congrArg₂ Cell.mk (congrArg Prod.fst h) (congrArg Prod.snd h)
  have c : #Cell ≤ #I := by
    apply (mk_le_of_injective inj).trans
    rw [mk_prod,lift_id,lift_id,mk_finset_of_infinite]
    exact (mul_le_mul' (mk_le_aleph0.trans hi) le_rfl).trans_eq (mul_eq_self hi)
  rw [mk_finsupp_of_infinite,max_eq_left c,label_card]

theorem exp_bound (g : GCH) (x : Cardinal.{0}) (hx : ℵ₀ ≤ x) :
    (succ ℵ₁) ^ x = max (succ ℵ₁) (succ x) := by
  rw [← g _ aleph0_lt_aleph_one.le,← Cardinal.power_mul,mul_eq_max aleph0_lt_aleph_one.le hx]
  rcases le_total ℵ₁ x with h | h
  · rw [max_eq_right h, g _ hx, g _ aleph0_lt_aleph_one.le,max_eq_right (succ_le_succ h)]
  · rw [max_eq_left h, g _ aleph0_lt_aleph_one.le, max_eq_left (succ_le_succ h)]

theorem exp_omega (g : GCH) : (succ (ℵ₁ : Cardinal.{0})) ^ ℵ₀ = succ ℵ₁ := by
  rw [exp_bound g _ le_rfl,max_eq_left (succ_le_succ aleph0_lt_aleph_one.le)]

theorem size_line (g : GCH) : #Line ≤ succ ℵ₁ := by
  let code (a : ℕ × (ℕ → P × ℕ)) : Line :=
    if a.1 = 0 then ⟨∅,Set.countable_empty⟩ else ⟨Set.range a.2, Set.countable_range _⟩
  have onto : Function.Surjective code := by
    rintro ⟨s,hs⟩
    rcases s.eq_empty_or_nonempty with rfl | non
    · exact ⟨(0,fun _ => (0,0)),rfl⟩
    obtain ⟨f,rfl⟩ := hs.exists_eq_range non
    exact ⟨(1,f),rfl⟩
  have h : ℵ₀ ≤ succ (ℵ₁ : Cardinal.{0}) := aleph0_lt_aleph_one.le.trans (le_succ _)
  apply (mk_le_of_surjective onto).trans
  simp only [mk_prod,mk_arrow,mk_nat,lift_id,size_order]
  rw [mul_eq_max h le_rfl,max_eq_left h,exp_omega g,mul_eq_max le_rfl h,max_eq_right h]

/-- This counts names for every characteristic function and indeed every
natural-valued function on a ground set of the indicated cardinality. -/
theorem power_bound (g : GCH) (X : Type) (hx : ℵ₀ ≤ #X) :
    #(X → Line) ≤ max (succ ℵ₁) (succ #X) := by
  rw [mk_arrow,lift_id,lift_id,← exp_bound g _ hx]
  exact power_le_power_right (size_line g)

theorem bookkeeping (g : GCH) : ∃ D : Book, Function.Surjective D := by
  have bound : #Name ≤ #I := by
    apply (power_bound g ℕ mk_nat.ge).trans
    rw [mk_nat,label_card,max_eq_left (succ_le_succ aleph0_lt_aleph_one.le)]
  obtain ⟨e⟩ := (Cardinal.le_def ..).mp bound
  have : Nonempty Name := ⟨fun _ => ⟨∅,Set.countable_empty⟩⟩
  exact ⟨_,Function.invFun_surjective e.injective⟩

end
end InvariantsUniversality.FixedMoving.Iteration
