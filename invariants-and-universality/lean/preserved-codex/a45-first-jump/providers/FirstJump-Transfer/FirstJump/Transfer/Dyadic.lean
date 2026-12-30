import FirstJump.Transfer.Distribution

namespace FirstJump.Transfer
open Set MeasureTheory Filter
open InvariantsUniversality.JPCube
open scoped ENNReal Topology
noncomputable section

variable {v : Cantor → ℝ} {num : Cantor → ℕ → ℕ}

def lo (num : Cantor → ℕ → ℕ) (y : Cantor) (n : ℕ) : ℝ := (num y n : ℝ) / 2^n
def hi (num : Cantor → ℕ → ℕ) (y : Cantor) (n : ℕ) : ℝ := ((num y n:ℝ) + 1) / 2^n

def dyadic (num : Cantor → ℕ → ℕ) (E : Set Cantor) : Set ℝ :=
  {t | ∃ y n, PiNat.cylinder y n ⊆ E ∧ t ∈ Ioo (lo num y n) (hi num y n)}

/-- Endpoints of the dyadic grid including zero and one. -/
def gridEnds : Set ℝ := range fun p : ℕ × ℕ => (p.1:ℝ) / 2^p.2

theorem off_grid {z : ℝ} (h : Irrational z) : z ∉ gridEnds := by
  rintro ⟨⟨k,n⟩,rfl⟩
  exact h ⟨(k:ℚ) / 2^n,by push_cast; rfl⟩

theorem dyadic_open (E : Set Cantor) : IsOpen (dyadic num E) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨y,n,h,u⟩
  exact ⟨_,fun _ w => ⟨y,n,h,w⟩,isOpen_Ioo,u⟩

namespace PrefixData
variable (D : PrefixData v num)
include D

theorem cell (y : Cantor) (n : ℕ) :
    v y ∈ Icc (lo num y n) (hi num y n) :=
  ⟨(div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr (D.bounds y n).1,
    (le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr (D.bounds y n).2⟩

theorem unit (y : Cantor) (n : ℕ) :
    0 ≤ lo num y n ∧ hi num y n ≤ 1 := by
  have b : num y n < 2^n := by
    induction n with
    | zero => simp [D.z]
    | succ n ih =>
      have u : (y n).toNat < 2 := by cases y n <;> decide
      rw [D.next,pow_succ]
      omega
  refine ⟨by unfold lo; positivity,(div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (show num y n + 1 ≤ 2^n from b)

theorem inside {y z : Cantor} {n : ℕ} (h : v z ∈ Ioo (lo num y n) (hi num y n)) :
    z ∈ PiNat.cylinder y n := by
  have pp : 0 < (2:ℝ)^n := by positivity
  have h1 := (div_lt_iff₀ pp).mp h.1
  have h2 := (lt_div_iff₀ pp).mp h.2
  have a : num y n < num z n + 1 := by exact_mod_cast h1.trans_le (D.bounds z n).2
  have b : num z n < num y n + 1 := by exact_mod_cast (D.bounds z n).1.trans_lt h2
  exact D.eq_iff.mp (by omega)

theorem through {y : Cantor} (hy : v y ∉ gridEnds) (n : ℕ) :
    v y ∈ Ioo (lo num y n) (hi num y n) := by
  refine ⟨(D.cell y n).1.lt_of_ne (fun e => hy ⟨(num y n,n),e⟩),
    (D.cell y n).2.lt_of_ne (fun e => hy ⟨(num y n+1,n),?_⟩)⟩
  simpa [hi] using e.symm

theorem dyadic_sub {E : Set Cantor} : v ⁻¹' dyadic num E ⊆ E := by
  rintro z ⟨y,n,h,u⟩
  exact h (D.inside u)

theorem dyadic_mem {E : Set Cantor} (he : IsOpen E) {y : Cantor} (hy : v y ∉ gridEnds) :
    v y ∈ dyadic num E ↔ y ∈ E := by
  refine ⟨fun h => D.dyadic_sub h,fun h => ?_⟩
  obtain ⟨n,_,hn⟩ := exists_prefix he h 0
  exact ⟨y,n,hn,D.through hy n⟩

theorem dyadic_ae {E : Set Cantor} (he : IsOpen E) :
    v ⁻¹' dyadic num E =ᵐ[fairHaar] E := by
  have cnt : gridEnds.Countable := countable_range _
  have h : ∀ᵐ z ∂fairHaar, v z ∉ gridEnds := by
    rw [ae_iff]
    simp only [not_not]
    exact le_zero_iff.mp ((D.source_le cnt.measurableSet).trans_eq (cnt.measure_zero _))
  filter_upwards [h] with z hz
  exact propext (D.dyadic_mem he hz)

theorem dyadic_unit (E : Set Cantor) : dyadic num E ⊆ Icc 0 1 := by
  rintro z ⟨y,n,_,l,u⟩
  exact ⟨(D.unit y n).1.trans l.le,u.le.trans (D.unit y n).2⟩

theorem dyadic_inter {E : Set Cantor} (he : IsOpen E) {B : Set ℝ} (hb : MeasurableSet B) :
    volume (dyadic num E ∩ B) = fairHaar (E ∩ v ⁻¹' B) := by
  have a : dyadic num E ∩ B ⊆ Icc 0 1 := inter_subset_left.trans (D.dyadic_unit E)
  have e := D.source_mass ((dyadic_open (num:=num) E).measurableSet.inter hb)
  rw [inter_eq_self_of_subset_left a,preimage_inter] at e
  rw [← e]
  apply measure_congr
  filter_upwards [D.dyadic_ae he] with z hz
  exact propext (and_congr (iff_of_eq hz) Iff.rfl)

theorem dyadic_mass {E : Set Cantor} (he : IsOpen E) :
    volume (dyadic num E) = fairHaar E := by
  simpa using D.dyadic_inter he MeasurableSet.univ

theorem dyadic_mono {E F : Set Cantor} (hf : IsOpen F) (h : fairHaar (E \ F) = 0) :
    volume (dyadic num E \ dyadic num F) = 0 := by
  have a : dyadic num E \ dyadic num F ⊆ Icc 0 1 :=
    sdiff_subset.trans (D.dyadic_unit E)
  have e := D.source_mass ((dyadic_open (num:=num) E).measurableSet.diff (dyadic_open (num:=num) F).measurableSet)
  rw [inter_eq_self_of_subset_left a,preimage_sdiff] at e
  rw [← e,← ae_le_set]
  filter_upwards [ae_le_set.mpr h,D.dyadic_ae hf] with z hz h'
  exact fun u => h'.symm ▸ hz (D.dyadic_sub u)

theorem inside_exact {q t : ℝ} {y : Cantor} :
    v y ∈ Ioo q t ↔ ∃ n, q < lo num y n ∧ hi num y n < t := by
  constructor
  · rintro ⟨l,u⟩
    obtain ⟨n,h⟩ := exists_pow_lt_of_lt_one (lt_min (sub_pos.mpr l) (sub_pos.mpr u))
      (by norm_num : (2:ℝ)⁻¹ < 1)
    rw [inv_pow,lt_min_iff] at h
    obtain ⟨b,d⟩ := D.cell y n
    have e : hi num y n - lo num y n = ((2:ℝ)^n)⁻¹ := by
      unfold lo hi
      ring
    exact ⟨n,by linarith [h.1],by linarith [h.2]⟩
  rintro ⟨n,l,u⟩
  exact ⟨l.trans_le (D.cell y n).1,(D.cell y n).2.trans_lt u⟩

end PrefixData
end
end FirstJump.Transfer
