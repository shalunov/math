import Tagged1795
import Printed1795

/-! Ordinary comparisons for §17.9.5.
The cardinals, tables and lists in this file belong to one universe.
No evaluation of Boolean-valued names is postulated. -/

noncomputable section
namespace IU179
open Cardinal IU1631 IU1794 InvariantsUniversality.MissingColors
universe u
variable {κ θ : Cardinal.{u}} {S J : Type u} {X : S → Type u}

/-- The ordinary tables missed by all decoders, even with unrestricted
choices of one color for each tagged face. -/
def Unread (X : S → Type u) {R : Type u} (D : J → (S → Color κ) → R) :=
  {A : Tuple X → R // ∀ j, ¬ ReadsFaces X κ (D j) A}

/-- Lower bounds for this specific system of deleted coordinates. -/
def FaceBoundAt (κ : Cardinal.{u}) (X : S → Type u) : Prop :=
  ∀ (J : Type u) (D : J → (S → Color κ) → Color κ),
    Covers (dropFace X) D → 2 ^ κ ≤ #J

theorem tableCount [Finite S] {R : Type u} (hr : #R = κ) (hk : ℵ₀ ≤ κ)
    (hx : ∀ i, #(X i) ≤ κ) : #(Tuple X → R) ≤ 2 ^ κ := by
  rw [mk_arrow, lift_id, lift_id, hr]
  exact (power_le_power_left (aleph0_pos.trans_le hk).ne' (finitePi hk hx)).trans_eq
    (power_self_eq hk)

theorem singleRule [Finite S] [Nontrivial S] (hk : ℵ₀ ≤ κ)
    (hx : ∀ i, #(X i) ≤ κ) (A : Tuple X → Color κ) :
    ∃ D, Reads (dropFace X) D A :=
  every_target_individually_readable hk (joint X)
    (fun _ => mk_range_le.trans (finitePi hk hx)) A

/-- If a list misses fewer than the full number of tables, repair it by
adding one decoder per missed table. This does not require regularity of 2^κ. -/
theorem FaceBoundAt.unread [Finite S] [Nontrivial S] (h : FaceBoundAt κ X)
    (hk : ℵ₀ ≤ κ) (hx : ∀ i, #(X i) ≤ κ)
    {R : Type u} (hr : #R = κ) (hj : #J < 2 ^ κ)
    (D : J → (S → Color κ) → R) : #(Unread X D) = 2 ^ κ := by
  classical
  refine le_antisymm ((mk_subtype_le _).trans (tableCount hr hk hx)) (le_of_not_gt ?_)
  intro hsmall
  obtain ⟨b⟩ : Nonempty (R ≃ Color κ) := Cardinal.eq.mp (hr.trans (mk_ord_toType κ).symm)
  choose repair reads using fun a : Unread X D => singleRule hk hx (b ∘ a.val)
  let L : J ⊕ Unread X D → (S → Color κ) → Color κ :=
    Sum.elim (fun j => b ∘ D j) repair
  have hc : Covers (dropFace X) L := by
    intro A
    by_cases e : ∃ j, ReadsFaces X κ (D j) (b.symm ∘ A)
    · obtain ⟨j,f,hf⟩ := e
      refine ⟨.inl j, reads_iff.mp ⟨f,fun x => ?_⟩⟩
      exact b.eq_symm_apply.mp (hf x)
    · let a : Unread X D := ⟨b.symm ∘ A, fun j h' => e ⟨j,h'⟩⟩
      refine ⟨.inr a, ?_⟩
      have he : b ∘ a.val = A := funext fun x => b.apply_symm_apply (A x)
      exact he ▸ reads a
  have lt : #(J ⊕ Unread X D) < 2 ^ κ := by
    rw [mk_sum, lift_id, lift_id]
    exact add_lt_of_lt (hk.trans (cantor κ).le) hj hsmall
  exact lt.not_ge (h _ L hc)

/-- Construct a bank attaining the bound on the very same axes. -/
theorem FaceBoundAt.exactNumber [Finite S] [Nontrivial S] (h : FaceBoundAt κ X)
    (hk : ℵ₀ ≤ κ) (hx : ∀ i, #(X i) ≤ κ) :
    ExactDecoderNumber (k := κ) (dropFace X) (2 ^ κ) := by
  choose rule hread using singleRule hk hx
  have cov : Covers (dropFace X) rule := fun a => ⟨a, hread a⟩
  exact ⟨⟨_,rule,le_antisymm (tableCount (mk_ord_toType κ) hk hx) (h _ rule cov),cov⟩,h⟩

theorem faceInstances {n : ℕ} (hn : 2 ≤ n) (hs : #S = n) : Finite S ∧ Nontrivial S := by
  obtain ⟨e⟩ := mk_eq_nat_iff.mp hs
  have : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1,hn⟩, by simp⟩⟩
  exact ⟨Finite.of_equiv _ e.symm, e.nontrivial⟩

theorem FaceLower.toNumbers (h : FaceLower κ θ) (hk : ℵ₀ ≤ κ) (ht : θ ≤ κ) :
    FaceNumbers κ θ := by
  intro n hn
  obtain ⟨S,X,hs,hx,b⟩ := h n hn
  obtain ⟨_,_⟩ := faceInstances hn hs
  exact ⟨S,X,hs,hx,FaceBoundAt.exactNumber b hk (fun i => (hx i).trans ht)⟩

theorem faceNumbers_iff_tagged (hk : ℵ₀ ≤ κ) (ht : θ ≤ κ) {R : Type u} (hr : #R = κ) :
    FaceNumbers κ θ ↔ TaggedOmission κ θ R := by
  refine ⟨?_,fun h => (h.lower hr).toNumbers hk ht⟩
  intro h n hn
  obtain ⟨S,X,hs,hx,e⟩ := h n hn
  obtain ⟨_,_⟩ := faceInstances hn hs
  refine ⟨S,X,hs,hx,fun J hj D => ?_⟩
  have hm := FaceBoundAt.unread e.2 hk (fun i => (hx i).trans ht) hr hj D
  obtain ⟨a⟩ := mk_ne_zero_iff.mp (hm.trans_ne (zero_le.trans_lt (cantor κ)).ne')
  exact ⟨a.val,a.property⟩

/-- The ordinary system minimum is attained precisely when the exact
independent-projection minimum is attained, with no cardinality restriction. -/
theorem number_iff_system [Nonempty S] (X : S → Type u) {ν : Cardinal.{u}} :
    ExactDecoderNumber (k := κ) (dropFace X) ν ↔ (faceSystem X).v κ = ↑ν := by
  constructor
  · rintro ⟨⟨J,D,hJ,hD⟩,minim⟩
    have hbank := System.reindex ((cover_iff X D).mpr hD) hJ
    have ht : (faceSystem X).v κ ≠ ⊤ :=
      fun he => System.impossible_iff.mp (System.v_top.mp he) ⟨ν,hbank⟩
    obtain ⟨ρ,hρ⟩ := WithTop.ne_top_iff_exists.mp ht
    obtain ⟨⟨L,c⟩,low⟩ := System.v_spec hρ.symm
    have cp : Covers (dropFace X) (fun j => L j PUnit.unit) :=
      (cover_iff X _).mp c
    have vρ := (minim _ _ cp).trans_eq (mk_ord_toType ρ)
    have ρv : ρ ≤ ν := le_of_not_gt fun lt => low _ (ord_lt_ord.mpr lt) hbank
    exact hρ.symm.trans (congrArg _ (le_antisymm ρv vρ))
  · intro h
    obtain ⟨⟨L,c⟩,low⟩ := System.v_spec h
    refine ⟨⟨ν.ord.ToType,fun j => L j PUnit.unit,mk_ord_toType _,(cover_iff X _).mp c⟩,?_⟩
    intro J D hD
    exact le_of_not_gt fun lt => low _ (ord_lt_ord.mpr lt)
      (System.reindex ((cover_iff X D).mpr hD) rfl)

theorem faceNumbers_iff_system : FaceNumbers κ θ ↔ SystemNumbers κ θ := by
  constructor
  · intro h n hn
    obtain ⟨S,X,hs,hx,e⟩ := h n hn
    have := (faceInstances hn hs).2
    exact ⟨S,inferInstance,X,hs,hx,(number_iff_system X).mp e⟩
  · intro h n hn
    obtain ⟨S,_,X,hs,hx,e⟩ := h n hn
    exact ⟨S,X,hs,hx,(number_iff_system X).mpr e⟩

/-- Compare the ordinary color space with actual bit streams. The lift
is needed since the latter live in the bottom universe. -/
theorem continuum_iff_bits : κ = 𝔠 ↔ Nonempty (Color κ ≃ (ℕ → Bool)) := by
  refine ⟨colorBits, fun h => ?_⟩
  have he := lift_mk_eq.{u,0,0}.mpr h
  rw [mk_ord_toType, mk_arrow, mk_nat, mk_bool, lift_id, lift_id, two_power_aleph0,
    lift_continuum, lift_uzero] at he
  exact he

end IU179
