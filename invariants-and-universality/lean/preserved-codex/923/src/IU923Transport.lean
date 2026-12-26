import IU923FreePR

/-! Effective pullbacks and the exact reduction to the all-free input.
This file does not assume an effective selector. -/
open MeasureTheory
open scoped ENNReal
namespace IU923

theorem hyp_overlay {q r : Q} (hq : hyp (cq q)) (hr : hyp (cq r)) :
    hyp (cq (overlay q r)) := by
  apply hyp_of_pre (hyp_pair hq hr) (.comp .overlayPrefix (.pair (.map .fst) (.map .snd)))
  intro n
  change run _ (pre (pairB (cq q) (cq r)) n) = _
  simp only [PR.run_comp, PR.run_pair, PR.run_map_pre, fst_pairB, snd_pairB, PR.run_overlayPrefix]

theorem proj.subst {A : Type} {a b : A → B} {P : A → Prop} (h : proj b P)
    {z : B} (hz : hyp z) (f : PR)
    (hf : ∀ x n, run f (Nat.pair (pre z n) (pre (a x) n)) = pre (b x) n) : proj a P := by
  obtain ⟨t, ht⟩ := h
  let g : PR := .comp t (.pair (.comp f (.pair (.comp .fst .snd) .fst)) (.comp .snd .snd))
  refine (hz.1.withParam a g).congr (fun x => ?_)
  simp only [g, PR.run_comp, PR.run_pair, PR.run_fst, PR.run_snd, Nat.unpair_pair, hf]
  exact (ht x).symm

theorem light.subst {A : Type} {a b : A → B} {P : A → Prop} (h : light b P)
    {z : B} (hz : hyp z) (f : PR)
    (hf : ∀ x n, run f (Nat.pair (pre z n) (pre (a x) n)) = pre (b x) n) : light a P :=
  ⟨h.1.subst hz f hf, h.2.subst hz f hf⟩

theorem light.comp {A D : Type} {c : A → B} {P : A → Prop} (h : light c P)
    (f : D → A) : light (c ∘ f) (P ∘ f) :=
  ⟨h.1.comp f, h.2.comp f⟩

theorem light_fill {q : Q} (hq : hyp (cq q)) {P : W → Set B}
    (h : light cp (fun p => p.2 ∈ P p.1)) :
    light cp (fun p => p.2 ∈ P (fill q p.1)) := by
  exact (h.comp (fun p : W × B => (fill q p.1,p.2))).subst hq .fillPrefix
    (fun p n => PR.run_fillPrefix q p.1 p.2 n)

def cw (x : W) (n : ℕ) := (x n.unpair.1 n.unpair.2).toNat

theorem light_section {y : B} (hy : hyp y) {P : W → Set B}
    (h : light cp (fun p => p.2 ∈ P p.1)) :
    light cw (fun x => y ∈ P x) := by
  let bit : PR := .comp .nth (.pair (.comp .snd .fst) .snd)
  let arg : PR := .comp .nth (.pair (.comp .fst .fst) .snd)
  refine (h.comp (fun x : W => (x,y))).subst hy (.synchronized (.pair bit arg)) ?_
  intro x n
  apply PR.run_synchronized
  intro j hj
  simp only [bit, arg, PR.run_comp, PR.run_pair, PR.run_fst, PR.run_snd, Nat.unpair_pair,
    PR.run_nth_pre, ite_eq_left hj]
  rfl

def violates (q : Q) (x : W) (i j : ℕ) := ∃ b, q i j = some b ∧ x i j ≠ b

theorem saturation_iff (q : Q) (x : W) :
    D q x ↔ {i | {j | violates q x i j}.Infinite}.Finite := by
  constructor
  · rintro ⟨z, hz, hf⟩
    refine hz.subset fun i hi => Set.Infinite.mono ?_ hi
    rintro j ⟨b, hb, hne⟩
    change x i j ≠ z i j
    rwa [hf i j b hb]
  · intro h
    let z : W := fun i j => (q i j).getD (x i j)
    refine ⟨z, h.subset (fun i hi => Set.Infinite.mono ?_ hi), ?_⟩
    · intro j hj
      change x i j ≠ (q i j).getD (x i j) at hj
      cases eq : q i j with
      | none => simp [eq] at hj
      | some b => exact ⟨b, eq, by simpa [eq] using hj⟩
    · intro i j b hb
      simp [z, hb]

theorem F_refl (x : W) : F x x := by
  simp [F, Set.Infinite]

theorem saturation_constant_iff {P : W → Set B} (hi : ∀ x z, F x z → P x = P z)
    (q : Q) (y : B) :
    (∀ x, D q x → y ∈ P x) ↔ ∀ x, fits q x → y ∈ P x := by
  constructor
  · exact fun h x hx => h x ⟨x, F_refl x, hx⟩
  · rintro h x ⟨z, hxz, hz⟩
    rw [hi x z hxz]
    exact h z hz

def Large (P : W → Set B) : Prop :=
  (∃ μ : Measure B, law μ ∧ ∀ x, 0 < μ (P x)) ∨
    (∀ x, ¬ IsMeagre (P x)) ∨ (∀ x, (P x).Nonempty ∧ IsSigmaCompact (P x))

theorem Large.comp {P : W → Set B} (h : Large P) (f : W → W) : Large (P ∘ f) := by
  rcases h with ⟨μ, hμ, hp⟩ | hc | hk
  · exact .inl ⟨μ, hμ, fun x => hp (f x)⟩
  · exact .inr (.inl fun x => hc (f x))
  · exact .inr (.inr fun x => hk (f x))

def FreeGoal : Prop :=
  ∀ P : W → Set B, (∀ x z, F x z → P x = P z) →
    light cp (fun p => p.2 ∈ P p.1) → Large P →
    ∃ (r : Q) (y : B), legal r ∧ hyp (cq r) ∧ hyp y ∧ ∀ x, fits r x → y ∈ P x

theorem printed_iff_free : Printed923 ↔ FreeGoal := by
  constructor
  · intro h P hi he hl
    have h₀ : legal (fun _ _ => none) := by
      intro i m
      exact (Set.infinite_univ : (Set.univ : Set ℕ).Infinite).mono (fun _ _ => rfl)
    obtain ⟨r, y, hr, -, her, hy, hyP⟩ := h _ P h₀ hyp_cq_free hi he hl
    exact ⟨r, y, hr, her, hy, (saturation_constant_iff hi r y).mp hyP⟩
  · intro h q P hq heq hi he hl
    obtain ⟨r, y, hr, her, hy, hyP⟩ := h (P ∘ fill q)
      (fun x z hxz => hi _ _ ((F_fill_iff hq x z).mpr hxz))
      (light_fill heq he) (Large.comp hl (fill q))
    refine ⟨overlay q r, y, legal_overlay hq hr, overlay_extends q r,
      hyp_overlay heq her, hy, (saturation_constant_iff hi _ y).mpr ?_⟩
    intro x hx
    obtain ⟨w, hw, rfl⟩ := (fits_overlay_iff hq x).mp hx
    exact hyP w hw

end IU923
