import E2Ranks

/-! Shared budgets for a packet, including the length accounting on both
sides of the birth splice. This module assigns no letters. -/
noncomputable section
namespace ToralAbC.Nested.Budget.Packet
open Symbolic Feldman Window

variable {ι : Type} [Fintype ι] (F : Packet ι)

theorem cut_budget : F.u+1 ≤ F.A := by unfold A;omega
theorem row_budget : 2*F.b ≤ F.A := by
  have := F.repeat_adequate.2.2
  unfold A;omega

theorem certificate : Certificate F.n F.b F.A (2^F.b) F.c :=
  ⟨rfl,F.row_budget,rfl⟩

theorem common_L : F.L = unitLength F.u F.A := by
  have hx : F.X = 2^(F.v*digits F.M) := (pow_mul _ _ _).symm
  have hy : F.Y = 2^(F.w*digits F.N) := (pow_mul _ _ _).symm
  have ha : F.A - (F.u+1) = 2+F.z+F.v*digits F.M+F.w*digits F.N := by
    unfold A;omega
  rw [L,hx,hy,unitLength,ha,pow_add 2 _ (F.w*digits F.N),pow_add 2 _ (F.v*digits F.M),
    pow_add 2 2 F.z]
  rfl

theorem packed : Layout (prime F.n) F.J F.L F.k := by
  rw [common_L]
  exact aligned_cut _ _ F.cut_budget

theorem timed (t : ℕ) : F.U₂*F.T₁ t = F.J*(2*(F.L*t)) := by
  rw [U₂,U₁,T₁,L];ring

def Regimes :=
  let r := prime F.n
  (∀ t, F.T₁ t = t * 2^(F.w*digits F.N)) ∧
  F.U₂ = F.U₁ * 2^(F.v*digits F.M) ∧
  F.k = F.U₂ * F.T₁ (r^2) ∧
  F.k = F.U₂ * F.T₁ (r^2-r) + F.U₂ * F.T₁ r ∧
  F.U₂ * F.T₁ (r^2) = F.J*(2*(F.L*r^2)) ∧
  F.U₂ * F.T₁ (r^2-r) = F.J*(2*(F.L*(r^2-r))) ∧
  F.U₂ * F.T₁ r = F.J*(2*(F.L*r)) ∧
  margins r F.J F.k = F.U₂ * F.T₁ r ∧
  Layout r F.J F.L F.k

theorem regimes : F.Regimes := by
  let r := prime F.n
  refine ⟨fun t => congrArg (t * ·) (pow_mul 2 F.w (digits F.N)).symm,
    congrArg (F.U₁ * ·) (pow_mul 2 F.v (digits F.M)).symm,?_,?_,F.timed _,F.timed _,
    F.timed _,?_,F.packed⟩
  · rw [timed,F.packed.1,width_eq];ring
  · rw [timed,timed,F.packed.1]
    unfold width edge Window.inner
    ring
  · exact F.packed.2.2.2.2.2.2.2.2.2.1.trans (F.timed _).symm

def Law :=
  Certificate F.n F.b F.A (2^F.b) F.c ∧
  (2^F.b)^2 ∣ F.c ∧ 0 < F.c ∧ 0 < F.k ∧
  F.k = Twist.blocks F.n F.a.q * F.c ∧
  F.k / 2^F.b = multiplicity F.n F.a F.b F.A ∧
  (prime F.n).Prime ∧ Scale.p F.n < prime F.n ∧
  Scale.Jmin F.n ∣ F.J ∧ 2*Scale.R (F.n+1)^2 < Scale.Jmin F.n ∧
  Layout (prime F.n) (Scale.Jmin F.n)
    (Twist.blocks F.n F.a.q * unitLength (windowExponent F.n) F.A) F.k ∧
  F.Regimes ∧
  (8*F.J^6 ≤ 2^F.z ∧ 2^(8*Scale.E F.n) ≤ 2^F.z ∧ 2*F.b ≤ F.z) ∧
  (2*(Scale.R (F.n+1))^2 ≤ F.U₁ ∧
    2*(2*F.J^3)^2 ≤ F.U₁ ∧ 2^(8*Scale.E F.n) ≤ F.U₁) ∧
  (∀ i, F.PerHistory i) ∧
  Function.Injective F.coarseSlots ∧ Function.Injective F.fineSlots ∧
  Function.Injective F.placeCoarse ∧ Function.Injective F.placeFine ∧
  Function.Injective F.placeOriginalFine

theorem law : F.Law := by
  obtain ⟨hd,hl⟩ := printed_cut F.n F.a F.cut_budget F.window_floor
  exact ⟨F.certificate,column_square F.certificate,columns_pos _ _,
    Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) F.a.pos) (columns_pos _ _),rfl,
    Nat.div_eq_of_eq_mul_right (pow_pos (by decide) _) (cancel_rows F.certificate _),
    Scale.p_prime _,Scale.p_mono (Nat.lt_succ_self _),hd,Scale.Jmin_big _,hl,F.regimes,
    F.repeat_adequate,F.U₁_bound,F.per_history,F.coarseSlots.injective,F.fineSlots.injective,
    F.placeCoarse.injective,F.placeFine.injective,F.placeOriginalFine.injective⟩

end ToralAbC.Nested.Budget.Packet
