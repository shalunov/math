module
public import Steps
@[expose] public section
noncomputable section
open Set MvPolynomial Submodule
namespace EAC.ResultI.Count

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K} {a b : Row n} {Q : Bi}

theorem first_step (hq : Generic V q) (hf : Free V) (hm : Minor a b)
    (hQ : Q ≠ 0) (h0 : bi Q (form q a 0) (form q b 0) = 0)
    {r s : ℤ} (hne : r ≠ 0 ∨ s ≠ 0) :
    ∃ k : ℕ, tr q a b Q r s k = 0 ∧ tr q a b Q r s (k+1) ≠ 0 := by
  classical
  have h := breaks hq hf hm hQ hne
  have h' := Nat.find_spec h
  cases he : Nat.find h with
  | zero => rw [he] at h'; exact (h' (by simpa [tr] using h0)).elim
  | succ k =>
    rw [he] at h'
    exact ⟨k,not_not.mp (Nat.find_min h (show k < _ by omega)),h'⟩

abbrev Z2 := ℤ × ℤ
def StepsBound (V : Set (Point n)) (a b : Row n) :=
  ∃ C : ℕ, ∀ (t : ℝ) (u v : ℂ) (d : Z2), d ≠ 0 → ∀ S : Finset Z2,
    (∀ z ∈ S, dots V a b u v t z ∧ dots V a b u v t (z+d)) → S.card ≤ C

theorem fixed_steps (hq : Generic V q) (hc : AddDim V 1) (hf : Free V) (hm : Minor a b) :
    StepsBound V a b := by
  classical
  obtain ⟨Q,hQ,h0⟩ := relation hq hc a b
  obtain ⟨W,⟨U,hU⟩,hw⟩ := translate_span Q (form q a 0) (form q b 0)
  obtain ⟨C,h⟩ := affine_zeros hq hc (fun i : ↥U => i.val)
  refine ⟨C,fun t u v d hd S hs => ?_⟩
  have hn : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra! hn
    exact hd (Prod.ext hn.1 hn.2)
  obtain ⟨k,hk,hnk⟩ := first_step hq hf hm hQ h0 hn
  choose p hp ha hb using fun z : ↥S => (hs z.val z.property).1.2.2
  let g : ↥S → Vec n := fun z => (p z).1
  have hg : Function.Injective g := by
    intro z w e
    have h₁ := congrArg (lin a) e
    have h₂ := congrArg (lin b) e
    unfold g at h₁ h₂
    rw [ha,ha,add_right_inj] at h₁
    rw [hb,hb,add_right_inj] at h₂
    exact Subtype.ext (Prod.ext (Int.cast_injective (mul_right_cancel₀ turn_ne h₁))
      (Int.cast_injective (mul_right_cancel₀ turn_ne h₂)))
  have mem : tr q a b Q d.1 d.2 (k+1) ∈ span ℂ (range (fun i : ↥U => i.val)) := by
    rw [show range (fun i : ↥U => i.val) = ↑U from Subtype.range_coe, hU]
    exact hw _ _
  have hh := h _ mem hnk (Finset.univ.image g) (by
    intro x hx
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨p',hp',ha',hb'⟩ := (hs z.val z.property).2.2.2
    obtain ⟨e,he⟩ := at_point hq (hp z)
    obtain ⟨e',he'⟩ := at_point hq hp'
    refine ⟨e,he,?_⟩
    have hz := at_tr he' a b Q d.1 d.2 k
    rw [hk,map_zero,ha',hb'] at hz
    rw [at_tr he,ha,hb]
    refine Eq.trans ?_ hz.symm
    all_goals simp only [Prod.fst_add,Prod.snd_add,Int.cast_add,Nat.cast_add,Nat.cast_one]
    all_goals congr 1 <;> ring)
  simpa only [Finset.card_image_of_injective _ hg,Finset.card_univ,Fintype.card_coe] using hh

end EAC.ResultI.Count
end
