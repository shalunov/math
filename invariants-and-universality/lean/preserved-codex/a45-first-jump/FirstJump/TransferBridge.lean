import FirstJump.MinimaBridge
import FirstJump.Transfer

/-! The theorem statement permits signed rational approximations. Replace
each negative term by zero before applying the exact transfer provider. -/
open Set MeasureTheory Filter
open scoped Topology
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.InvariantChoice.FiniteSlices
open RR (Cone At)
namespace FirstJump
noncomputable section
variable {x f m : Tape} {H : ActualDegrees → ActualDegrees}

theorem transfer_name (h : LeftCE x m) : Transfer.LeftCE x m := by
  obtain ⟨a,b,c,u,v,k,g,t⟩ := h
  let r := fun i => max (rational a b c i) 0
  refine ⟨r,⟨fun i => a i - b i,fun i => (c i).succ,.diff u v,.comp .succ k,
    fun i => Nat.succ_pos _,fun i => ?_⟩,fun _ _ l => max_le_max (g l) le_rfl,?_⟩
  · simp only [r,rational,Nat.cast_succ]
    by_cases l : b i ≤ a i
    · rw [Nat.cast_sub l,max_eq_left]
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast l)) (by positivity)
    have e := (lt_of_not_ge l).le
    rw [Nat.sub_eq_zero_of_le e,Nat.cast_zero,zero_div,max_eq_right]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast e)) (by positivity)
  have q := t.max (tendsto_const_nhds (x := (0:ℝ)))
  rw [max_eq_left (RR.Binary.number m).property.1] at q
  exact q

theorem common_test_iff (d : ActualTuringLe x f) :
    Tested x f ↔ Minima.CommonTest x f := by
  refine ⟨?_,of_common_test⟩
  rintro ⟨z,r,l,a,b,u,v,g⟩
  exact (Transfer.commonTest_iff d).mpr ⟨z,r,transfer_name l,_,_,
    ⟨a,u,fun _ => rfl⟩,⟨b,v,fun _ => rfl⟩,g⟩

/-- Every representative at each cofinal input, with both indices allowed
to vary and with literal containment for the transferred test. -/
theorem cofinal_every_minimum (d : Cone (At H ActualTuringLe)) (t : Cofinal (At H Tested)) :
    Cofinal (fun x => ∀ f, H (actualDegree x) = actualDegree f →
      ∀ z, Minima.RandomMinimum x z → Transfer.LiteralTests x f z) := by
  intro b
  obtain ⟨x,l,⟨y,e,h⟩,v,w,k⟩ := cofinal_cone t d b
  have u := k.trans ((actualDegree_eq_iff _ _).mp (w.symm.trans e)).1
  refine ⟨x,l,fun f q z m => ?_⟩
  obtain ⟨V,W,a,c,s⟩ := Transfer.transfer u ((common_test_iff u).mp h) m
  exact ⟨V,W,a.mono ((actualDegree_eq_iff _ _).mp (e.symm.trans q)).1,c,s⟩
end
end FirstJump
