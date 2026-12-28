module
public import EACTightRankZeroSplit2A

/-!
# Theorem 2A. Reduction to the algebraic-endpoint samples

Translation spends only constant elements of the original rational
span. When passing to a single character the argument and character
are paired. No rotundity assertion on an image is needed.
-/
@[expose] public section
noncomputable section
open Set Filter Cardinal EAC.ResultI
namespace EAC.Theorem2A
variable {ι : Type} {m n : ℕ} {U : Ultrafilter ι} {a : Vec n} {x : ι → Vec m}

structure EndpointData (U : Ultrafilter ι) (a : Vec n) (x : ι → Vec m) : Prop where
  bound : trank ℂ (allValues U x) ≤ m
  tor : ∀ b : Row m, b ≠ 0 → Transcendental ℂ (rowSample U x b)
  span : SpanSamples U a x
  alg : ∀ j, endpoints U x j ∈ algSamples U

theorem translated_span (hx : SpanSamples U a x) {c : Vec m} (hc : ∀ j, c j ∈ Gamma a) :
    SpanSamples U a (fun i => x i - c) :=
  hx.mono fun _ hi j => (Gamma a).sub_mem (hi j) (hc j)

theorem translated_rank (U : Ultrafilter ι) (x : ι → Vec m) (c : Vec m) :
    trank ℂ (allValues U (fun i => x i - c)) ≤ trank ℂ (allValues U x) := by
  let S := allValues U x
  let L := IntermediateField.adjoin ℂ S
  have hs : allValues U (fun i => x i - c) ⊆ (L : Set (Ultra U)) := by
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · change arguments U x j - algebraMap ℂ (Ultra U) (c j) ∈ L
      exact L.sub_mem (IntermediateField.subset_adjoin _ _ (Or.inl (mem_range_self j)))
        (L.algebraMap_mem _)
    change sampleExp U ((fun i => x i j) - (fun _ => c j)) ∈ L
    rw [sampleExp_sub]
    exact L.div_mem (show endpoints U x j ∈ L from
      IntermediateField.subset_adjoin _ _ (Or.inr (mem_range_self j))) (L.algebraMap_mem _)
  exact ((geom _).cRk_mono (hs.trans (adjoin_field_in_closure ℂ S))).trans
    ((geom _).cRk_closure _).le

theorem translated_character (U : Ultrafilter ι) (x : ι → Vec m) (c : Vec m) (b : Row m) :
    rowSample U (fun i => x i - c) b = rowSample U x b / endpt U (lin b c) := by
  have he : (fun i => lin b (x i - c)) = (fun i => lin b (x i)) - (fun _ => lin b c) := by
    ext i
    simp only [Pi.sub_apply,lin,mul_sub,Finset.sum_sub_distrib]
  unfold rowSample
  rw [he,sampleExp_sub]
  rfl

theorem translated_data (hx : SpanSamples U a x) (hd : trank ℂ (allValues U x) ≤ m)
    (ht : ∀ b : Row m, b ≠ 0 → Transcendental ℂ (rowSample U x b))
    (h : ∀ j, InShift a (endpoints U x j)) :
    ∃ y : ι → Vec m, EndpointData U a y := by
  choose c hc he using h
  refine ⟨fun i => x i - c,(translated_rank U x c).trans hd,?_,translated_span hx hc,?_⟩
  · intro b hb halg
    rw [translated_character] at halg
    have hmul := halg.mul (isAlgebraic_algebraMap (R := ℂ) (A := Ultra U) (Complex.exp (lin b c)))
    apply ht b hb
    change IsAlgebraic ℂ (rowSample U x b / endpt U (lin b c) * endpt U (lin b c)) at hmul
    rwa [div_mul_cancel₀ _ (endpt_ne U _)] at hmul
  intro j
  change sampleExp U ((fun i => x i j) - (fun _ => c j)) ∈ algSamples U
  rw [sampleExp_sub]
  exact he j

def pairedArgument (x : ι → Vec m) (b : Row m) (i : ι) : Vec 1 := fun _ => lin b (x i)

theorem paired_values (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) :
    allValues U (pairedArgument x b) ⊆ {rowArgument U x b,rowSample U x b} := by
  rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
  · exact Or.inl rfl
  exact Or.inr rfl

theorem paired_character (U : Ultrafilter ι) (x : ι → Vec m) (b : Row m) (v : Row 1) :
    rowSample U (pairedArgument x b) v = rowSample U x (v 0 • b) := by
  unfold rowSample
  congr 1
  funext i
  simp only [lin,pairedArgument,Fin.sum_univ_one,Pi.smul_apply,smul_eq_mul,Int.cast_mul,
    Finset.mul_sum,mul_assoc]

theorem SampleFold.endpoint_reduction (h : SampleFold U x) (hx : SpanSamples U a x)
    (hp : 0 < m) (hm : m ≤ 2) :
    ∃ k, 0 < k ∧ k ≤ m ∧ ∃ y : ι → Vec k, EndpointData U a y := by
  by_cases he : ∀ j, InShift a (endpoints U x j)
  · exact ⟨m,hp,le_rfl,translated_data hx h.bound h.tor he⟩
  push Not at he
  obtain ⟨j,hj⟩ := he
  obtain ⟨b,hb,hb'⟩ := h.exists_shift hx hp
  have hsp : SpanSamples U a (pairedArgument x b) :=
    (hx.row b).mono fun _ hv _ => hv
  refine ⟨1,one_pos,hp,translated_data hsp ?_ ?_ (fun _ => hb')⟩
  · rw [Nat.cast_one]
    exact ((geom _).cRk_mono (paired_values U x b)).trans (h.shift_row_bound hx hm hj hb')
  intro v hv
  rw [paired_character]
  apply h.tor
  have hv₀ : v 0 ≠ 0 := by
    intro hv'
    exact hv (funext fun i => (congrArg v (Subsingleton.elim i 0)).trans hv')
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hb
  intro he
  exact mul_ne_zero hv₀ (show b l ≠ 0 from hl) (congrFun he l)

end EAC.Theorem2A
end
