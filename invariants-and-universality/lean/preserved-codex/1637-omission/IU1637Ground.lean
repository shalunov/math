import IU1637Interface

set_option autoImplicit false
set_option warningAsError true
universe u
open Cardinal Order Set IU1637Cohen
namespace IU1637
variable {ρ lam κ θ : Cardinal.{u}} {M : Type u}

theorem cover_le (hc : GroundWordCover θ κ lam M) : cover θ κ lam ≤ #M :=
  csInf_le' ⟨M, rfl, hc⟩

/-- All small sets form an admissible family, so the least size is attained. -/
theorem cover_attained (h : lam ≤ κ) :
    ∃ I : Type u, #I = cover θ κ lam ∧ GroundWordCover θ κ lam I := by
  let I := {T : Set (Carrier θ) // #T ≤ lam}
  have hc : GroundWordCover θ κ lam I :=
    ⟨Subtype.val, fun T => T.property.trans h, fun T hT => ⟨⟨T, hT⟩, Subset.rfl⟩⟩
  exact csInf_mem (s := {c : Cardinal.{u} | ∃ M : Type u, #M = c ∧ GroundWordCover θ κ lam M})
    ⟨#I, I, rfl, hc⟩

/-- Finite covers must cover all singletons, making the union itself a host. -/
theorem cover_cases (hρ : ℵ₀ ≤ ρ) (h : Radii ρ lam κ θ) :
    cover θ κ lam = 1 ∨ ℵ₀ ≤ cover θ κ lam := by
  obtain ⟨I, hI, S, hs, hc⟩ := cover_attained (θ := θ) h.guest
  have hlam := (hρ.trans (lt_succ ρ).le).trans h.repeats
  have hκ := hlam.trans h.guest
  rcases le_or_gt ℵ₀ (cover θ κ lam) with hge | hlt
  · exact Or.inr hge
  left
  have hsmall : #(⋃ i, S i) ≤ κ :=
    (mk_iUnion_le S).trans ((mul_le_mul' (hI.le.trans (hlt.le.trans hκ))
      (ciSup_le' hs)).trans_eq (mul_eq_self hκ))
  have hall : (univ : Set (Carrier θ)) ⊆ ⋃ i, S i := by
    intro y _
    obtain ⟨i, hi⟩ := hc {y} ((mk_singleton y).le.trans (one_lt_aleph0.le.trans hlam))
    exact mem_iUnion.2 ⟨i, hi (mem_singleton y)⟩
  have hsingle : GroundWordCover θ κ lam PUnit.{u+1} :=
    ⟨fun _ => ⋃ i, S i, fun _ => hsmall,
      fun T _ => ⟨PUnit.unit, (subset_univ T).trans hall⟩⟩
  obtain ⟨i, _⟩ := hc ∅ ((mk_set_eq_zero_iff.mpr rfl).le.trans zero_le)
  have hnonempty : #PUnit.{u+1} ≤ #I :=
    mk_le_of_injective (f := fun _ : PUnit.{u+1} => i) (fun a b _ => Subsingleton.elim a b)
  exact le_antisymm ((cover_le hsingle).trans_eq mk_punit)
    (mk_punit.symm.le.trans (hnonempty.trans_eq hI))

/-- For each requested label the initial support contains a repetition.
The additional words cannot contain the entire successor-sized fibre. -/
theorem project_cover_fixed (S : M → Set (Word ρ θ)) (_hs : ∀ m, #(S m) ≤ κ)
    (hc : ∀ T : Set (Carrier θ), #T ≤ lam → ∃ m : M, ∃ U : Set (Word ρ θ),
      #U ≤ ρ ∧ ∀ y ∈ T, ∀ j : Carrier (succ ρ), (y, j) ∈ S m ∪ U) :
    ∀ T : Set (Carrier θ), #T ≤ lam → ∃ m : M, T ⊆ Prod.fst '' S m := by
  intro T hT
  obtain ⟨m, U, hU, hinc⟩ := hc T hT
  refine ⟨m, ?_⟩
  intro y hy
  by_contra hn
  have allU (j : Carrier (succ ρ)) : (y, j) ∈ U :=
    (hinc y hy j).resolve_left (fun hj => hn ⟨(y, j), hj, rfl⟩)
  let e : Carrier (succ ρ) → U := fun j => ⟨(y, j), allU j⟩
  have he : Function.Injective e := fun _ _ h => congrArg (fun u : U => u.val.2) h
  exact (lt_succ ρ).not_ge ((mk_ord_toType (succ ρ)).symm.le.trans
    ((mk_le_of_injective he).trans hU))

theorem project_cover (S : M → Set (Word ρ θ)) (hs : ∀ m, #(S m) ≤ κ)
    (hc : ∀ T : Set (Carrier θ), #T ≤ lam → ∃ m : M, ∃ U : Set (Word ρ θ),
      #U ≤ ρ ∧ ∀ y ∈ T, ∀ j : Carrier (succ ρ), (y, j) ∈ S m ∪ U) :
    GroundWordCover θ κ lam M :=
  ⟨fun m => Prod.fst '' S m, fun m => mk_image_le.trans (hs m), project_cover_fixed S hs hc⟩

end IU1637
