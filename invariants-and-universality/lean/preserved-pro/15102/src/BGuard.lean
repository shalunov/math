import BParam
import BTComparable

namespace Blocks.System
open scoped Classical
open InvariantsUniversality.Deletion.SupportPacking

variable {k I : Type} [Field k] {lie : Bool} {T : Set (Term k × Term k)} {n r : ℕ}
    {P : I → Sheet k (ℕ → k) ℝ ℕ} (A : System P lie T n)

def Guard (P : I → Sheet k (ℕ → k) ℝ ℕ) : Prop :=
  ∀ m : ℕ, MeasurableSet {v : Params m | ∃ i, Set.range v ⊆ (P i).region}

def Agrees (A : System P lie T n) (Φ : A.E.V →ₗ[k] (ℕ → k) × (ℕ → k)) : Prop :=
  ∀ i x, Φ (retain A.gen A.del (P i).region x) = (P i).data (A.p i x)

theorem off_word (v : Fin (r+1) → ℝ × ℕ)
    (h : ¬∃ i, Set.range (Prod.fst ∘ v) ⊆ (P i).region) :
    word A.E.op r (A.g ∘ v) = 0 := by
  apply A.sep
  intro i s
  rw [map_zero,map_zero,retain_word]
  split
  · rw [map_word _ (A.mul i)]
    obtain ⟨z,hz,hout⟩ := Set.not_subset.mp (show ¬ Set.range (Prod.fst ∘ v) ⊆ (P i).region
      from fun e => h ⟨i,e⟩)
    obtain ⟨t,rfl⟩ := hz
    exact word_zero _ _ _ t ((A.seed i (v t)).trans ((A.good i).2.2.1 _ hout))
  · exact map_zero _

variable {Φ : A.E.V →ₗ[k] (ℕ → k) × (ℕ → k)}

theorem read_full (hΦ : A.Agrees Φ) (i : I) (v : Fin (r+1) → ℝ × ℕ)
    (h : Set.range (Prod.fst ∘ v) ⊆ (P i).region) :
    Φ (word A.E.op r (A.g ∘ v)) = (P i).entry r v := by
  rw [← A.read_word, ← hΦ i, retain_word]
  have sub : (↑(Finset.univ.image (Prod.fst ∘ v)) : Set ℝ) ⊆ (P i).region := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact h (Set.mem_range_self _)
  rw [ite_eq_left sub]

def Visible [MeasurableSpace k] (A : System P lie T n)
    (Φ : A.E.V →ₗ[k] (ℕ → k) × (ℕ → k)) : Prop :=
  ∀ r ≤ n, ∀ w : Fin (r+1) → ℕ, Measurable (fun v : Params (r+1) =>
    Φ (word A.E.op r (A.g ∘ fun j => (v j,w j))))

theorem visible_of_readers [MeasurableSpace k] {H : Params (n+1) → Sheet.Values n ℕ (ℕ → k)}
    (hH : Measurable H) (A : System (fun i : Sheet.readers lie T n H => i.val) lie T n)
    {Φ : A.E.V →ₗ[k] (ℕ → k) × (ℕ → k)} (hΦ : A.Agrees Φ)
    (guard : Guard (fun i : Sheet.readers lie T n H => i.val)) :
    A.Visible Φ := by
  intro r hr w
  let s : Fin (n+1) := ⟨r,Nat.lt_succ_of_le hr⟩
  have pad : Measurable (fun v : Params (r+1) => padToWidth s v) := by
    apply Measurable.of_eval
    intro i
    unfold padToWidth
    by_cases h : i.val < s.val+1
    · simp only [dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [dite_eq_right h]
      exact measurable_pi_apply _
  let good := {v : Params (r+1) | ∃ i : Sheet.readers lie T n H, Set.range v ⊆ i.val.region}
  let f := fun v : Params (r+1) => H (padToWidth s v) s (padToWidth s w)
  have mf : Measurable f :=
    (measurable_pi_apply _).comp ((measurable_pi_apply _).comp (hH.comp pad))
  have me : Measurable (fun v => if v ∈ good then f v else 0) :=
    Measurable.ite (guard _) mf measurable_const
  convert me using 1
  funext v
  symm
  by_cases hv : v ∈ good
  · rw [ite_eq_left hv]
    obtain ⟨i,hi⟩ := hv
    rw [A.read_full hΦ i (fun j => (v j,w j)) hi]
    have inR (j) : padToWidth s v j ∈ i.val.region := by
      apply hi
      unfold padToWidth
      split <;> exact Set.mem_range_self _
    unfold f
    rw [← i.property.2 _ inR]
    unfold Sheet.encode
    simp only [padToWidth_liftSlot]
    rfl
  · rw [ite_eq_right hv,A.off_word (fun j => (v j,w j)) hv,map_zero]

end Blocks.System
