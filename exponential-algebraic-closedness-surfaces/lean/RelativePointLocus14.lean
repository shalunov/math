module
public import SlabCharacter14
public import RelativeRestore14

@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {K : Type} [Field K] [Algebra ℂ K] {n d : ℕ}

/-- Complex points of the torus closure of one genuine generic point, taken
    in the original EAC parent topology. -/
def pointLocus (z : Coord n → K) : Set (Point n) :=
  {p | Torus p.2 ∧ ∀ P : MvPolynomial (Coord n) ℂ, aeval z P = 0 → eval (coords p) P = 0}

theorem pointLocus_zero {z : Coord n → K} (hy : ∀ i, z (.inr i) ≠ 0)
    (P : MvPolynomial (Coord n) ℂ) : aeval z P = 0 ↔ ∀ p ∈ pointLocus z, eval (coords p) P = 0 := by
  constructor
  · exact fun h p hp => hp.2 P h
  intro h
  by_contra hn
  let B : MvPolynomial (Coord n) ℂ := ∏ i : Fin n, X (.inr i)
  have hB : aeval z B ≠ 0 := by simpa [B] using Finset.prod_ne_zero_iff.mpr (fun i _ => hy i)
  obtain ⟨t,ht,htz⟩ := EAC.ResultI.realize z (P*B) (by rw [map_mul]; exact mul_ne_zero hn hB)
  let p : Point n := (t ∘ Sum.inl,t ∘ Sum.inr)
  have eq : coords p = t := by funext i; cases i <;> rfl
  have hbt : eval t B ≠ 0 := right_ne_zero_of_mul (show eval t P * eval t B ≠ 0 by
    rwa [← map_mul])
  have hp : p ∈ pointLocus z := by
    refine ⟨fun i => ?_,fun Q hQ => eq ▸ htz Q hQ⟩
    have H : (∏ i : Fin n, t (.inr i)) ≠ 0 := by simpa [B] using hbt
    exact (Finset.prod_ne_zero_iff.mp H) i (Finset.mem_univ i)
  apply ht
  rw [map_mul,←eq,h p hp,zero_mul]

theorem pointLocus_closed (z : Coord n → K) : ClosedG (pointLocus z) := by
  refine ⟨fun p hp => hp.1,fun p ht h => ⟨ht,?_⟩⟩
  intro P hP
  exact h _ (poly_eval P) (fun p hp => hp.2 P hP)

theorem pointLocus_irred {z : Coord n → K} (hy : ∀ i, z (.inr i) ≠ 0) : Irred (pointLocus z) := by
  constructor
  · by_contra hn
    have h := (pointLocus_zero hy 1).mpr (fun p hp => (hn ⟨p,hp⟩).elim)
    simp at h
  intro f g hf hg hfg
  obtain ⟨P,hP⟩ := as_polynomial hf
  obtain ⟨Q,hQ⟩ := as_polynomial hg
  simp_rw [hP,hQ] at hfg ⊢
  have h := (pointLocus_zero hy (P*Q)).mpr (fun p hp => by rw [map_mul]; exact hfg p hp)
  rw [map_mul,mul_eq_zero] at h
  exact h.imp (pointLocus_zero hy P).mp (pointLocus_zero hy Q).mp

theorem pointLocus_dominant {z : Coord n → K} (hy : ∀ i, z (.inr i) ≠ 0)
    (t : Fin d → Coord n) : Dominant (pointLocus z) (fun p => coords p ∘ t) ↔
      AlgebraicIndependent ℂ (z ∘ t) := by
  have H (P : MvPolynomial (Fin d) ℂ) : aeval (z ∘ t) P = 0 ↔
      ∀ p ∈ pointLocus z, eval (coords p ∘ t) P = 0 := by
    simpa only [aeval_rename,eval_rename] using pointLocus_zero hy (rename t P)
  constructor
  · intro h
    rw [algebraicIndependent_iff]
    intro P hP
    apply MvPolynomial.funext
    intro u
    rw [map_zero]
    exact h _ (poly_eval P) ((H P).mp hP) u
  intro h f hf hzero u
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at hzero ⊢
  rw [algebraicIndependent_iff.mp h P ((H P).mpr hzero),map_zero]

theorem pointLocus_rank {z : Coord n → K} (hy : ∀ i, z (.inr i) ≠ 0) {ι : Type}
    (t : ι → Coord n) :
    AtLeast (pointLocus z) (fun p => coords p ∘ t) d ↔
      ∃ s : Fin d ↪ ι, AlgebraicIndependent ℂ (z ∘ (t ∘ s)) :=
  exists_congr (fun s => pointLocus_dominant hy (t ∘ s))

def linPolynomial (a : Row n) : MvPolynomial (Coord n) ℂ := ∑ i, C (a i:ℂ) * X (.inl i)
def posPolynomial (a : Row n) : MvPolynomial (Coord n) ℂ := ∏ i, X (.inr i)^(a i).toNat

theorem signed_product {L : Type*} [Field L] (a : Row n) (y : Fin n → L) (hy : ∀ i, y i ≠ 0) :
    ∏ i, y i^(a i) = (∏ i, y i^(a i).toNat) / (∏ i, y i^(-a i).toNat) := by
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp only [← zpow_natCast,← zpow_sub₀ (hy i),Int.toNat_sub_toNat_neg]

/-- Pass the two exact freeness tests on the generic point to complex points;
    constants on the source are exactly complex constants, not arbitrary
    elements of its function field. -/
theorem pointLocus_free {z : Coord n → K} (hy : ∀ i, z (.inr i) ≠ 0)
    (hadd : ∀ (a : Row n), a ≠ 0 → ∀ c : ℂ, (∑ i, (a i : K)*z (.inl i)) ≠ algebraMap ℂ K c)
    (hmul : ∀ (a : Row n), a ≠ 0 → ∀ c : ℂ, (∏ i, z (.inr i)^(a i)) ≠ algebraMap ℂ K c) :
    Free (pointLocus z) := by
  classical
  intro a ha c
  constructor
  · by_contra! h
    have hh := (pointLocus_zero hy (linPolynomial a - C c)).mpr (fun p hp => by
      simpa [linPolynomial,lin,coords] using sub_eq_zero.mpr (h p hp))
    exact hadd a ha c (by simpa [linPolynomial,sub_eq_zero] using hh)
  by_contra! h
  let P := posPolynomial a - C c * posPolynomial (-a)
  have clear {L : Type} [Field L] (y : Fin n → L) (ht : ∀ i, y i ≠ 0) (b : L) :
      (∏ i, y i^(a i)) = b ↔
        (∏ i, y i^(a i).toNat) - b*(∏ i, y i^(-a i).toNat) = 0 := by
    rw [signed_product a y ht,div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (ht i))),
      sub_eq_zero]
  have hh := (pointLocus_zero hy P).mpr (fun p hp => by
    simpa [P,posPolynomial,coords] using (clear p.2 hp.1 c).mp (h p hp))
  apply hmul a ha c
  apply (clear _ hy _).mpr
  simpa [P,posPolynomial] using hh

end EAC.ResultI.Count.HP.Path.Relative
end
