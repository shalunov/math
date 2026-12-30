import Gametheory.Brouwer_product

/-!
# Simultaneous fixed points for the Hilbert cube

Use the product of two-vertex simplices for the finite problems.
Compactness realizes the intersection of the nested sets of exact partial solutions.
-/

open Set TopologicalSpace
open scoped unitInterval

noncomputable section
namespace FirstJump.Majorants

abbrev Cube := ℕ → I

private abbrev Segment := Gametheory.finiteSimplex ℝ (Fin 2)

private def put (x : I) : Segment :=
  ⟨![x.val, 1 - x.val], by
    constructor
    · intro i
      fin_cases i
      · exact x.property.1
      · exact sub_nonneg.mpr x.property.2
    · simp [Fin.sum_univ_two]⟩

private def get (y : Segment) : I :=
  ⟨y.val 0, y.property.1 0, by
    have h := y.property.2
    rw [Fin.sum_univ_two] at h
    exact (le_add_of_nonneg_right (y.property.1 1)).trans h.le⟩

private lemma put_cont : Continuous put := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val
  · exact continuous_const.sub continuous_subtype_val

private lemma get_cont : Continuous get :=
  ((continuous_apply 0).comp continuous_subtype_val).subtype_mk _

private theorem fix_fin (n : ℕ) (f : (Fin (n+1) → I) → Fin (n+1) → I) (hf : Continuous f) :
    ∃ x, f x = x := by
  let a : (Fin (n+1) → I) → Fin (n+1) → Segment := fun x i => put (x i)
  let b : (Fin (n+1) → Segment) → Fin (n+1) → I := fun y i => get (y i)
  have ha : Continuous a := continuous_pi fun i => put_cont.comp (continuous_apply i)
  have hb : Continuous b := continuous_pi fun i => get_cont.comp (continuous_apply i)
  obtain ⟨y, hy⟩ := Brouwer_Product (fun _ : Fin (n+1) => (2 : ℕ+)) (a ∘ f ∘ b)
    (ha.comp (hf.comp hb))
  exact ⟨b y, congrArg b hy⟩

theorem cube_fixed (f : Cube → Cube) (hf : Continuous f) : ∃ p, f p = p := by
  let S (n : ℕ) := {p : Cube | ∀ i : Fin (n+1), f p i = p i}
  have hclosed (n : ℕ) : IsClosed (S n) := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq ((continuous_apply i.val).comp hf)
      (continuous_apply i.val)
  have hne (n : ℕ) : (S n).Nonempty := by
    let a : (Fin (n+1) → I) → Cube := fun x i => if h : i < n+1 then x ⟨i,h⟩ else 0
    have ha : Continuous a := by
      apply continuous_pi
      intro i
      by_cases h : i < n+1
      · simpa only [a, dite_eq_left h] using
          (continuous_apply (A := fun _ : Fin (n+1) => I) (⟨i,h⟩ : Fin (n+1)))
      · simp only [a, dite_eq_right h]
        exact continuous_const
    obtain ⟨x, hx⟩ := fix_fin n (fun x i => f (a x) i)
      (continuous_pi fun i => (continuous_apply i.val).comp (hf.comp ha))
    refine ⟨a x, fun i => ?_⟩
    exact (congrFun hx i).trans (by simp only [a, dite_eq_left i.isLt])
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
    (fun n _ h i => h i.castSucc) hne (hclosed 0).isCompact hclosed
  exact ⟨p, funext fun i => mem_iInter.mp hp i ⟨i, Nat.lt_succ_self _⟩⟩

end FirstJump.Majorants

