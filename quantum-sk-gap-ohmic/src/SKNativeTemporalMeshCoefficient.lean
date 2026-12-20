module
public import SKNativeTemporalLossScalar
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section
noncomputable section
open Finset Transfer Marked
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

theorem temporalSegment_card {n : ℕ} (a b : Fin (n+1)) :
    (temporalSegment a b).card=max a.val b.val-min a.val b.val := by
  let f : MeshEdge n→ℕ := Sum.elim Fin.val (fun _=>0)
  have hf : Set.InjOn f ↑(temporalSegment a b) := by
    intro x hx y hy h
    cases x with
    | inr x => simp [temporalSegment] at hx
    | inl x =>
      cases y with
      | inr y => simp [temporalSegment] at hy
      | inl y => exact congrArg Sum.inl (Fin.ext h)
  have he : (temporalSegment a b).image f=Ico (min a.val b.val) (max a.val b.val) := by
    ext x
    constructor
    · intro h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      cases e with
      | inl i => simpa [temporalSegment,f] using he
      | inr e => simp [temporalSegment] at he
    · intro hx
      have hx₁ := (mem_Ico.mp hx).2
      have hmax : max a.val b.val≤n := max_le (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt)
      let i : Fin n := ⟨x,hx₁.trans_le hmax⟩
      exact mem_image.mpr ⟨Sum.inl i,by simpa [temporalSegment,i] using (mem_Ico.mp hx),rfl⟩
  rw [←Finset.card_image_of_injOn hf,he,Nat.card_Ico]

theorem temporalSegment_product {n : ℕ} {Γ h : ℝ} (hΓ : 0<Γ) (hh : 0<h)
    (B : Fin (n+1)→Fin (n+1)→ℝ) (s : ℝ) (a b : Fin (n+1)) :
    (∏ e∈temporalSegment a b,ENNReal.ofReal (Real.tanh
      (retardedInterp (openMatrixJ (meshFreeBond (rho Γ h)) (fun _ _=>0)) (openMatrixJ 0 B) s e)^2)) =
      ENNReal.ofReal (Real.exp (-(4*Γ)*(h*|(a.val:ℝ)-(b.val:ℝ)|))) := by
  have he (e : MeshEdge n) (he : e∈temporalSegment a b) :
      retardedInterp (openMatrixJ (meshFreeBond (rho Γ h)) (fun _ _=>0)) (openMatrixJ 0 B) s e =
        meshFreeBond (rho Γ h) := by
    cases e with
    | inl i => simp [retardedInterp,openMatrixJ]
    | inr p => simp [temporalSegment] at he
  calc
    _ = ∏ _e∈temporalSegment a b,ENNReal.ofReal (Real.exp (-(4*Γ)*h)) := by
      apply Finset.prod_congr rfl
      intro e hep
      rw [he e hep,meshFreeBond_tanh (rho_range hΓ hh).1 (rho_range hΓ hh).2,rho,pow_two,←Real.exp_add]
      congr 2
      ring
    _ = _ := by
      rw [Finset.prod_const,←ENNReal.ofReal_pow (Real.exp_pos _).le,←Real.exp_nat_mul,temporalSegment_card]
      have hcast : ((max a.val b.val-min a.val b.val : ℕ):ℝ)=|(a.val:ℝ)-(b.val:ℝ)| := by
        rw [Nat.cast_sub (min_le_max),Nat.cast_max,Nat.cast_min]
        by_cases hab : (a.val:ℝ)≤(b.val:ℝ)
        · rw [max_eq_right hab,min_eq_left hab,abs_of_nonpos (sub_nonpos.mpr hab)]
          ring
        · have hba := le_of_not_ge hab
          rw [max_eq_left hba,min_eq_right hba,abs_of_nonneg (sub_nonneg.mpr hba)]
      rw [hcast]
      congr 2
      ring

end SKCold.Current
end
#print axioms SKCold.Current.temporalSegment_card
#print axioms SKCold.Current.temporalSegment_product
