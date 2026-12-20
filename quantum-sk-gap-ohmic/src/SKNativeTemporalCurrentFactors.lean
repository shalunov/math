module
public import SKColdCurrentLebowitz
public import SKCurrentIsingExpansion

@[expose] public section
noncomputable section
open Finset Filter Topology
open scoped ENNReal Classical BigOperators
namespace SKCold.Current

/-- Cofinal exact cube disintegration: finite products of nonnegative
coordinate weights with finite coordinate mass. No probability or
normalization assumptions on the factors. -/
theorem current_product_tsum {E α : Type} [Fintype E] (F : E→α→ℝ≥0∞)
    (hF : ∀ e,(∑' a,F e a)≠⊤) :
    (∑' f : E→α,∏ e,F e (f e))=∏ e,∑' a,F e a := by
  let cube := fun s : Finset α=>Fintype.piFinset fun _ : E=>s
  have hc : Tendsto cube atTop atTop := by
    apply tendsto_atTop.mpr
    intro S
    let t := S.biUnion (fun f=>univ.image f)
    filter_upwards [eventually_ge_atTop t] with s hs
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro e
    exact hs (mem_biUnion.mpr ⟨f,hf,mem_image_of_mem f (mem_univ e)⟩)
  have hS := (ENNReal.summable.hasSum :
    HasSum (fun f : E→α=>∏ e,F e (f e)) (∑' f : E→α,∏ e,F e (f e))).comp hc
  have hC (e : E) : Tendsto (fun s : Finset α=>∑ a∈s,F e a) atTop (𝓝 (∑' a,F e a)) :=
    ENNReal.summable.hasSum
  have hP (S : Finset E) : Tendsto (fun s : Finset α=>∏ e∈S,∑ a∈s,F e a)
      atTop (𝓝 (∏ e∈S,∑' a,F e a)) := by
    induction S using Finset.induction_on with
    | empty => simpa only [prod_empty] using tendsto_const_nhds
    | insert e S he hI =>
      simp only [prod_insert he]
      exact ENNReal.Tendsto.mul (hC e) (Or.inr (ENNReal.prod_ne_top fun i _=>hF i))
        hI (Or.inr (hF e))
  apply tendsto_nhds_unique hS
  apply (hP univ).congr
  intro s
  exact (Finset.sum_prod_piFinset s F).symm

/-- The product version used after conditioning on the two full parity
arrays. The set Q is the exact list of positive multiplicity temporal
edges required for a free path. -/
theorem occupied_product_tsum_lower {E α : Type} [Fintype E]
    (Q : Finset E) (F : E→α→ℝ≥0∞) (P : E→α→Prop) (η : E→ℝ≥0∞)
    (hF : ∀ e,(∑' a,F e a)≠⊤)
    (h : ∀ e∈Q,η e*(∑' a,F e a)≤∑' a,if P e a then F e a else 0) :
    (∏ e∈Q,η e)*(∑' f : E→α,∏ e,F e (f e))≤
      ∑' f : E→α,if ∀ e∈Q,P e (f e) then ∏ e,F e (f e) else 0 := by
  let F₁ (e : E) (a : α) := if e∈Q then if P e a then F e a else 0 else F e a
  have hF₁ (e : E) : (∑' a,F₁ e a)≠⊤ := ne_top_of_le_ne_top (hF e) (ENNReal.tsum_le_tsum (fun a=>by
    by_cases he : e∈Q <;> by_cases hp : P e a <;> simp [F₁,he,hp]))
  have heq (f : E→α) :
      (if ∀ e∈Q,P e (f e) then ∏ e,F e (f e) else 0)=∏ e,F₁ e (f e) := by
    by_cases hf : ∀ e∈Q,P e (f e)
    · rw [if_pos hf]
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e∈Q
      · simp [F₁,he,hf e he]
      · simp [F₁,he]
    · rw [if_neg hf]
      push Not at hf
      obtain ⟨e,he,hpe⟩ := hf
      symm
      apply Finset.prod_eq_zero (mem_univ e)
      simp [F₁,he,hpe]
  simp_rw [heq]
  rw [current_product_tsum F hF,current_product_tsum F₁ hF₁]
  rw [←(Finset.prod_ite_mem_eq Q η),←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro e _
  by_cases he : e∈Q
  · simp only [if_pos he,F₁]
    exact h e he
  · simp [F₁,he]

end SKCold.Current
end
#print axioms SKCold.Current.current_product_tsum
#print axioms SKCold.Current.occupied_product_tsum_lower
