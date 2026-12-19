module
public import Leibniz9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
variable {p r B C n b : ℕ} {f g : Space p → ℝ}

def massIndex (a : Index p) := ∑ i, a i

theorem marks_card (a : Index p) : (marks a).card = massIndex a := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (marks a) Finset.univ Prod.fst
  rw [show (marks a).filter (fun i => i.1 ∈ Finset.univ) = marks a by simp] at h
  calc
    _ = ∑ i, counts (marks a) i := h.symm
    _ = _ := by rw [counts_marks]; rfl

def JetBound (r B : ℕ) (f : Space p → ℝ) :=
  (∀ x, cube x → |f x| ≤ 1) ∧ ∃ D : Data p, Coherent r D ∧ D 0 = f ∧
    ∀ a, (∀ i, a i ≤ r) → ∀ x, cube x → |D a x| ≤ B

theorem JetBound.mul (hf : JetBound r B f) (hg : JetBound r C g) :
    JetBound r (2^(p*r)*(B*C)) (fun x => f x * g x) := by
  obtain ⟨h1,D,hd,ed,bd⟩ := hf
  obtain ⟨h2,E,he,ee,be⟩ := hg
  refine ⟨fun x hx => ?_,leibniz D E,leibniz_coherent hd he,?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (h1 _ hx) (abs_nonneg _)).trans (by simpa using h2 x hx)
  · have hm : marks (0 : Index p) = ∅ := by ext ⟨i,j⟩; simp [mark_iff]
    have hc : counts (∅ : Marks p) = 0 := by ext; simp [counts]
    funext x
    simp [leibniz,hm,hc,ed,ee]
  intro a ha x hx
  have hn : (marks a).card ≤ p*r := by
    rw [marks_card]
    simpa [massIndex] using Finset.sum_le_card_nsmul Finset.univ a r (fun i _ => ha i)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ ((B:ℝ)*C) ?_).trans
  · rw [nsmul_eq_mul,Finset.card_powerset]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)
  intro s hs
  rw [abs_mul]
  exact mul_le_mul (bd _ (fun i => (counts_le (Finset.mem_powerset.mp hs) i).trans (ha i)) x hx)
    (be _ (fun i => (counts_le Finset.sdiff_subset i).trans (ha i)) x hx)
    (abs_nonneg _) (by positivity)

theorem unit_jet (p r : ℕ) : JetBound r 1 (fun _ : Space p => (1:ℝ)) := by
  let D : Data p := fun a _ => if a = 0 then 1 else 0
  refine ⟨by simp,D,?_,by simp [D],?_⟩
  · intro a ha x y hx hy t ht
    have h (i : Fin p) : bump a i ≠ 0 := fun he => by
      have := congrFun he i
      simp [bump] at this
    simpa [D,h] using hasDerivAt_const t (D a x)
  intro a ha x hx
  simp only [D]
  split <;> simp

theorem product_jet {ι : Type} (s : Finset ι) (B : ℕ) (r p : ℕ) :
    ∃ C : ℕ, ∀ f : ι → Space p → ℝ, (∀ i, JetBound r B (f i)) →
      JetBound r C (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,fun f _ => by simpa using unit_jet p r⟩
  | @insert i s hi ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨2^(p*r)*(B*C),fun f h => ?_⟩
    simp_rw [Finset.prod_insert hi]
    exact (h i).mul (hC f h)

theorem JetBound.mono (h : JetBound r B f) (hB : B ≤ C) : JetBound r C f := by
  obtain ⟨ho,D,hd,he,hb⟩ := h
  exact ⟨ho,D,hd,he,fun a ha x hx => (hb a ha x hx).trans (by exact_mod_cast hB)⟩

theorem features_jet (n p b r B : ℕ) :
    ∃ C : ℕ, ∀ g : Space p → Space n, (∀ j, JetBound r B (fun u => g u j)) →
      ∀ i : Features n p b, JetBound r C (fun u => monomial i.1 (g u) i.2) := by
  choose c hc using fun i : Fin b => product_jet (Finset.range i.val) B r p
  obtain ⟨D,hD⟩ := Finite.bddAbove_range c
  obtain ⟨C,hC⟩ := product_jet (Finset.univ : Finset (Fin (p+1))) D r p
  refine ⟨C,fun g hg i => ?_⟩
  apply hC (fun j u => g u (i.1 j) ^ (i.2 j).val)
  intro j
  have h := hc (i.2 j) (fun _ u => g u (i.1 j)) (fun _ => hg _)
  simpa using h.mono (hD (mem_range_self _))
end EAC.ResultI.Count.HP.Geo
end
