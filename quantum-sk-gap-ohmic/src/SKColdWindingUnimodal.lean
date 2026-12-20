module
public import SKColdWindingConvolution

@[expose] public section
noncomputable section
open Filter Topology Set
open scoped ENNReal Classical
namespace SKCold.Winding

def Centered (f : ℤ → ℝ≥0∞) : Prop :=
  Function.Even f ∧ Antitone fun n : ℕ => f (n:ℤ)

theorem sample_centered {h : ℝ} (hh : 0<h) {H : ℝ → ℝ≥0∞}
    (hH : AntitoneOn H (Ici 0)) : Centered (symmetricSample h H) := by
  refine ⟨fun z => ?_,fun m n hmn => ?_⟩
  · simp only [symmetricSample,Int.cast_neg,mul_neg,abs_neg]
  · unfold symmetricSample
    apply mul_le_mul_of_nonneg_left _ zero_le
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity : 0≤h*(m:ℝ)),abs_of_nonneg (by positivity : 0≤h*(n:ℝ))]
    exact hH (by change 0≤h*(m:ℝ);positivity) (by change 0≤h*(n:ℝ);positivity)
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmn) hh.le)

private theorem centered_abs {f : ℤ → ℝ≥0∞} (hf : Centered f) (z : ℤ) :
    f (z.natAbs:ℤ)=f z := by
  rw [Int.natCast_natAbs]
  by_cases hz : 0≤z
  · rw [abs_of_nonneg hz]
  · rw [abs_of_neg (lt_of_not_ge hz),hf.1]

private theorem entry_ne_top {f : ℤ → ℝ≥0∞} (h : mass f≠∞) (z : ℤ) : f z≠∞ :=
  ne_top_of_le_ne_top h (ENNReal.le_tsum z)

private theorem pair_rearranged {a b c d : ℝ≥0∞} (hab : b≤a) (hcd : d≤c)
    (ha : a≠∞) (hc : c≠∞) : b*c+a*d≤a*c+b*d := by
  have hb := ne_top_of_le_ne_top ha hab
  have hd := ne_top_of_le_ne_top hc hcd
  apply (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hb hc,
    ENNReal.mul_ne_top ha hd⟩) (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ha hc,
    ENNReal.mul_ne_top hb hd⟩)).mp
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hb hc) (ENNReal.mul_ne_top ha hd),
    ENNReal.toReal_add (ENNReal.mul_ne_top ha hc) (ENNReal.mul_ne_top hb hd)]
  simp only [ENNReal.toReal_mul]
  have hab' := (ENNReal.toReal_le_toReal hb ha).mpr hab
  have hcd' := (ENNReal.toReal_le_toReal hd hc).mpr hcd
  nlinarith [mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr hcd')]

private theorem conv_even {f g : ℤ → ℝ≥0∞} (hf : Function.Even f) (hg : Function.Even g) :
    Function.Even (latticeConv f g) := by
  intro z
  let e : ℤ ≃ ℤ := Equiv.neg ℤ
  unfold latticeConv
  calc
    (∑' y : ℤ,f y*g (-z-y)) = ∑' y : ℤ,f (e y)*g (-z-e y) :=
      (e.tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro y
      change f (-y)*g (-z-(-y))=f y*g (z-y)
      rw [show -z-(-y)=-(z-y) by omega,hf y,hg (z-y)]

private theorem conv_nat_split (f g : ℤ → ℝ≥0∞) (n : ℕ) :
    latticeConv f g (n:ℤ) =
      ∑' j : ℕ, (f (j:ℤ)*g ((n:ℤ)-j)+f (-((j:ℤ)+1))*g ((n:ℤ)+j+1)) := by
  unfold latticeConv
  rw [integer_split,ENNReal.tsum_add]
  congr 1

private theorem conv_succ_split (f g : ℤ → ℝ≥0∞) (n : ℕ) :
    latticeConv f g ((n+1:ℕ):ℤ) =
      ∑' j : ℕ, (f ((j:ℤ)+1)*g ((n:ℤ)-j)+f (-(j:ℤ))*g ((n:ℤ)+j+1)) := by
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  unfold latticeConv
  calc
    _ = ∑' y : ℤ, f (e y)*g (((n+1:ℕ):ℤ)-e y) := (e.tsum_eq _).symm
    _ = ∑' y : ℤ, f (y+1)*g ((n:ℤ)-y) := by
      apply tsum_congr
      intro y
      change f (y+1)*g (((n+1:ℕ):ℤ)-(y+1))=_
      rw [show ((n+1:ℕ):ℤ)-(y+1)=(n:ℤ)-y by omega]
    _ = _ := by
      rw [integer_split,ENNReal.tsum_add]
      congr 1
      apply tsum_congr
      intro j
      rw [show Int.negSucc j+1=-(j:ℤ) by omega,
        show (n:ℤ)-Int.negSucc j=(n:ℤ)+j+1 by omega]

/-- Centered decreasing summable lattice rows stay centered decreasing
under convolution. Pairing j with -j-1 proves this directly, avoiding a
level-set representation or a claim about pointwise absolute phases. -/
theorem centered_conv {f g : ℤ → ℝ≥0∞} (hf : Centered f) (hg : Centered g)
    (hf₀ : mass f≠∞) (hg₀ : mass g≠∞) : Centered (latticeConv f g) := by
  refine ⟨conv_even hf.1 hg.1,antitone_nat_of_succ_le fun n => ?_⟩
  rw [conv_succ_split,conv_nat_split]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [hf.1, hf.1]
  apply pair_rearranged (hf.2 (Nat.le_succ j)) _ (entry_ne_top hf₀ _) (entry_ne_top hg₀ _)
  have hnat : ((n:ℤ)-(j:ℤ)).natAbs≤n+j+1 := by
    rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
    exact abs_le.mpr ⟨by omega,by omega⟩
  have hg' := hg.2 hnat
  simpa only [centered_abs hg,Nat.cast_add,Nat.cast_one] using hg'

theorem centered_steps {F P : ℤ → ℝ≥0∞} (hF : Centered F) (hP : Centered P)
    (hF₀ : mass F≠∞) (hP₀ : mass P≠∞) (n : ℕ) : Centered (convolutionSteps F P n) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    have hf : mass (convolutionSteps F P n)≠∞ := by
      rw [mass_convolutionSteps]
      exact ENNReal.mul_ne_top hF₀ (ENNReal.pow_ne_top hP₀)
    exact centered_conv ih hP hf hP₀

theorem centered_renewal {F P : ℤ → ℝ≥0∞} (hF : Centered F) (hP : Centered P)
    (hF₀ : mass F≠∞) (hP₀ : mass P≠∞) : Centered (renewalKernel F P) := by
  refine ⟨fun z => ?_,fun m n hmn => ?_⟩
  · exact tsum_congr (fun q => (centered_steps hF hP hF₀ hP₀ q).1 z)
  · exact ENNReal.tsum_le_tsum (fun q => (centered_steps hF hP hF₀ hP₀ q).2 hmn)

end SKCold.Winding
end

#print axioms SKCold.Winding.sample_centered
#print axioms SKCold.Winding.centered_conv
#print axioms SKCold.Winding.centered_renewal
