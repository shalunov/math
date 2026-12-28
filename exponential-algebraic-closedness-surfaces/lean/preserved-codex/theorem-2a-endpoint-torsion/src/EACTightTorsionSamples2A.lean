module
public import EACTightMann2A

/-!
# Theorem 2A. Separation of torsion blocks on the original samples

The orders of individual roots of unity can vary arbitrarily. It is
the length of the tested rational relation that controls separation.
-/
@[expose] public section
noncomputable section
open Set Filter
namespace EAC.Theorem2A
variable {ι κ : Type} {U : Ultrafilter ι}

theorem TorsionNumber.mul {x y : ℂ} (hx : TorsionNumber x) (hy : TorsionNumber y) :
    TorsionNumber (x*y) := by
  obtain ⟨m,hm,hx⟩ := hx
  obtain ⟨n,hn,hy⟩ := hy
  refine ⟨m*n,mul_ne_zero hm hn,?_⟩
  rw [mul_pow,pow_mul,hx,one_pow,one_mul,Nat.mul_comm,pow_mul,hy,one_pow]

theorem TorsionNumber.ne {x : ℂ} (hx : TorsionNumber x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨m,hm,h⟩ := hx
  rw [zero_pow hm] at h
  exact zero_ne_one h

def TorsionSample (z : Ultra U) : Prop :=
  ∃ f : ι → ℂ, sample U f = z ∧ ∀ᶠ i in (U : Filter ι), TorsionNumber (f i)

theorem torsion_sample_iff {f : ι → ℂ} :
    TorsionSample (sample U f) ↔ ∀ᶠ i in (U : Filter ι), TorsionNumber (f i) := by
  constructor
  · rintro ⟨g,hg,hh⟩
    exact (hh.and (sample_eq.mp hg)).mono fun _ h => h.2 ▸ h.1
  exact fun h => ⟨f,rfl,h⟩

theorem torsion_one (U : Ultrafilter ι) : TorsionSample (1 : Ultra U) :=
  ⟨fun _ => 1,map_one _,Eventually.of_forall fun _ => ⟨1,one_ne_zero,pow_one _⟩⟩

theorem TorsionSample.mul {x y : Ultra U} (hx : TorsionSample x) (hy : TorsionSample y) :
    TorsionSample (x*y) := by
  obtain ⟨f,rfl,hf⟩ := hx
  obtain ⟨g,rfl,hg⟩ := hy
  exact ⟨f*g,map_mul ..,(hf.and hg).mono fun _ h => h.1.mul h.2⟩

theorem TorsionSample.ne {z : Ultra U} (h : TorsionSample z) : z ≠ 0 := by
  obtain ⟨f,rfl,hf⟩ := h
  exact sample_ne_zero.mpr (hf.mono fun _ h => h.ne)

theorem rational_torsion_part (s : Finset κ) (c : κ → ℚ) {z : κ → ℂ}
    (hz : ∀ i ∈ s, TorsionNumber (z i)) (h : (∑ i ∈ s, (c i : ℂ) * z i) = 0)
    (p : κ → Prop) [DecidablePred p]
    (hs : ∀ i ∈ s, ∀ j ∈ s, p i → ¬p j → z i ^ s.card.factorial ≠ z j ^ s.card.factorial) :
    (∑ i ∈ s with p i, (c i : ℂ) * z i) = 0 := by
  classical
  let g (i : κ) := z i ^ s.card.factorial
  let t := s.filter p
  have hu : ∀ i ∈ t, g i ∈ t.image g := fun _ h => Finset.mem_image_of_mem _ h
  rw [← Finset.sum_fiberwise_of_maps_to hu]
  apply Finset.sum_eq_zero
  intro w hw
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  have he : t.filter (fun j => g j = g i) = s.filter (fun j => g j = g i) := by
    ext j
    simp only [t,Finset.mem_filter]
    obtain ⟨hi,hpi⟩ := Finset.mem_filter.mp hi
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by_contra fun hn =>
      hs i hi j h.1 hpi hn h.2.symm⟩,h.2⟩⟩
  rw [he]
  exact rational_torsion_group s c hz h _

theorem sample_rat_sum (U : Ultrafilter ι) (s : Finset κ) (c : κ → ℚ) (f : κ → ι → ℂ) :
    sample U (fun i => ∑ j ∈ s, (c j : ℂ) * f j i) =
      ∑ j ∈ s, (c j : Ultra U) * sample U (f j) := by
  have he : (fun i => ∑ j ∈ s, (c j : ℂ) * f j i) =
      ∑ j ∈ s, (fun _ => (c j : ℂ)) * f j := by
    ext i
    rw [Finset.sum_apply]
    rfl
  rw [he,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul,sample_const,map_ratCast]

theorem sampled_torsion_part (s : Finset κ) (c : κ → ℚ) {z : κ → Ultra U}
    (hz : ∀ i ∈ s, TorsionSample (z i))
    (h : (∑ i ∈ s, (c i : Ultra U) * z i) = 0)
    (p : κ → Prop) [DecidablePred p]
    (hs : ∀ i ∈ s, ∀ j ∈ s, p i → ¬p j → z i ^ s.card.factorial ≠ z j ^ s.card.factorial) :
    (∑ i ∈ s with p i, (c i : Ultra U) * z i) = 0 := by
  classical
  choose f hf using fun j => sample_surjective U (z j)
  have he : z = fun j => sample U (f j) := (funext hf).symm
  rw [he,← sample_rat_sum,sample_zero] at h ⊢
  have ht : ∀ᶠ i in (U : Filter ι), ∀ j ∈ s, TorsionNumber (f j i) :=
    (eventually_all_finset _).mpr fun j hj => torsion_sample_iff.mp (hf j ▸ hz j hj)
  let D := s.card.factorial
  have hp : ∀ᶠ i in (U : Filter ι), ∀ u ∈ s, ∀ v ∈ s,
      p u → ¬p v → f u i ^ D ≠ f v i ^ D := by
    refine (eventually_all_finset _).mpr fun u hu =>
      (eventually_all_finset _).mpr fun v hv => ?_
    by_cases h1 : p u ∧ ¬p v
    · have hn := hs u hu v hv h1.1 h1.2
      rw [← hf u,← hf v,← map_pow,← map_pow,← sub_ne_zero,← map_sub,sample_ne_zero] at hn
      exact hn.mono fun _ h _ _ => sub_ne_zero.mp h
    exact Eventually.of_forall fun _ ha hb => (h1 ⟨ha,hb⟩).elim
  exact (ht.and (h.and hp)).mono fun _ h' =>
    rational_torsion_part s c (z := fun j => f j _) h'.1 h'.2.1 p h'.2.2

end EAC.Theorem2A
end
