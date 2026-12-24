import IUPrintedDegreeOmegaPartitionStock

universe u v
namespace InvariantsUniversality.Chapter4.Interval
namespace DegreeOrdinal
open Ordinal Order Set Function
open scoped Classical
noncomputable section
set_option maxHeartbeats 2700000

private def finiteRemainder (x : Ordinal.{u}) : ℕ :=
  (Ordinal.lt_omega0.mp (Ordinal.mod_lt x omega0_ne_zero)).choose

private theorem finiteRemainder_cast (x : Ordinal.{u}) :
    x%ω=(finiteRemainder x : Ordinal.{u}) :=
  (Ordinal.lt_omega0.mp (Ordinal.mod_lt x omega0_ne_zero)).choose_spec

/-- Odd positions in each omega-sized block form a full suborder, and
no two positions are consecutive even across different omega-blocks. -/
theorem odd_successor_thin {l : Ordinal.{u}} (hl : IsSuccLimit l) :
    ∃ p : Rank l ↪o Rank l,
      (∀ r,∃ t : Ordinal.{u},(p r).1=Order.succ t) ∧
      ∀ r s,(p s).1≠(p r).1+1 := by
  obtain ⟨d,rfl⟩ := Ordinal.isSuccPrelimit_iff_omega0_dvd.mp hl.isSuccPrelimit
  let src (x : Rank ((ω : Ordinal.{u})*d)) : Ordinal.{u} := x.1/ω
  let rem (x : Rank ((ω : Ordinal.{u})*d)) := finiteRemainder x.1
  let tar (x : Rank ((ω : Ordinal.{u})*d)) : Ordinal.{u} := ((2*rem x+1 : ℕ) : Ordinal.{u})
  have decompose (x : Rank ((ω : Ordinal.{u})*d)) :
      ω*src x+(rem x : Ordinal.{u})=x.1 := by
    change ω*(x.1/ω)+(finiteRemainder x.1 : Ordinal.{u})=x.1
    rw [←finiteRemainder_cast,Ordinal.div_add_mod]
  have hb (x : Rank ((ω : Ordinal.{u})*d)) : src x<d :=
    (Ordinal.lt_mul_iff_div_lt omega0_ne_zero).mp x.2
  let put (x : Rank ((ω : Ordinal.{u})*d)) : Rank ((ω : Ordinal.{u})*d) :=
    ⟨ω*src x+tar x,(block_end (Ordinal.natCast_lt_omega0 (2*rem x+1))).trans_le
      (mul_le_mul_of_nonneg_left (Order.succ_le_iff.mpr (hb x)) zero_le)⟩
  have hp : StrictMono put := by
    intro x y h
    have hr : ω*src x+(rem x : Ordinal.{u})<ω*src y+(rem y : Ordinal.{u}) := by
      rw [decompose,decompose]
      exact h
    apply (block_lt_iff omega0_pos (Ordinal.natCast_lt_omega0 _) (Ordinal.natCast_lt_omega0 _)).2
    rcases (block_lt_iff omega0_pos (Ordinal.natCast_lt_omega0 _) (Ordinal.natCast_lt_omega0 _)).1 hr with
      h|⟨he,h⟩
    · exact Or.inl h
    · have e : rem x < rem y := Nat.cast_lt.mp h
      exact Or.inr ⟨he,Nat.cast_lt.mpr (by omega)⟩
  refine ⟨OrderEmbedding.ofStrictMono put hp,?_,?_⟩
  · intro r
    refine ⟨ω*src r+(2*rem r : ℕ),?_⟩
    change ω*src r+((2*rem r+1 : ℕ) : Ordinal.{u}) =
      Order.succ (ω*src r+((2*rem r : ℕ) : Ordinal.{u}))
    rw [Nat.cast_add_one,Order.succ_eq_add_one,add_assoc]
  · intro r s h
    change ω*src s+tar s=ω*src r+tar r+1 at h
    rcases lt_trichotomy (src r) (src s) with hlt|he|hlt
    · have hf : tar r+1<ω := by
        change ((2*rem r+1 : ℕ) : Ordinal.{u})+1<ω
        rw [←Nat.cast_add_one]
        exact Ordinal.natCast_lt_omega0 _
      have he := block_lt_of_index omega0_pos (r':=tar s) hlt hf
      rw [←add_assoc,←h] at he
      exact he.false
    · rw [he,add_assoc,add_right_inj] at h
      change ((2*rem s+1 : ℕ) : Ordinal.{u}) = ((2*rem r+1 : ℕ) : Ordinal.{u})+1 at h
      have hn : 2*rem s+1=(2*rem r+1)+1 := by exact_mod_cast h
      omega
    · have hl := block_lt_of_index (l:=(ω : Ordinal.{u})) omega0_pos (r':=tar r) hlt
        (Ordinal.natCast_lt_omega0 (2*rem s+1))
      rw [h] at hl
      exact (lt_add_one _).not_gt hl

theorem infinitePower_isSuccLimit (e : Ordinal.{u}) (he : 0<e) :
    IsSuccLimit ((ω : Ordinal.{u})^e) := by
  rcases Ordinal.zero_or_succ_or_isSuccLimit e with h|⟨d,rfl⟩|h
  · exact False.elim (he.ne' h)
  · rw [Order.succ_eq_add_one,Ordinal.opow_add_one]
    exact Ordinal.isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0
  · exact Ordinal.isSuccLimit_opow one_lt_omega0 h

/-- Literal one-block thinning for 4.5.4: the two colors may be read as
one paired finite color, while all retained ranks are successors and no
adjacent pair is retained. -/
theorem omega_power_successor_partition (e : Ordinal.{u}) (he : 0<e)
    {C : Type v} [Finite C] (f : Rank ((ω : Ordinal.{u})^e)→C) :
    ∃ c,∃ p : Rank ((ω : Ordinal.{u})^e) ↪o Rank ((ω : Ordinal.{u})^e),
      (∀ r,f (p r)=c) ∧
      (∀ r,∃ t : Ordinal.{u},(p r).1=Order.succ t) ∧
      ∀ r s,(p s).1≠(p r).1+1 := by
  obtain ⟨o,hO,hNo⟩ := odd_successor_thin (infinitePower_isSuccLimit e he)
  obtain ⟨c,⟨g⟩⟩ := omega_power_partition e (f ∘ o)
  let p := OrderEmbedding.ofStrictMono (fun r=>o (g r).1) (fun _ _ h=>o.strictMono (g.strictMono h))
  exact ⟨c,p,fun r=>(g r).2,fun r=>hO (g r).1,fun r s=>hNo (g r).1 (g s).1⟩

end
end DegreeOrdinal
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.DegreeOrdinal.omega_power_successor_partition
