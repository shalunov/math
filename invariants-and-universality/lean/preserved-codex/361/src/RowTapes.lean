import Resampling

namespace SingleRows
open FirstOrder
open scoped Classical

/-- The unfolded StructureTape and structureIso of IUPrimeExtensionStructureCore. -/
abbrev Tape := (Σ n : ℕ, ℕ × (Fin n → ℕ)) → Bool

def TapeIso (M N : Tape) := ∃ e : ℕ ≃ ℕ, ∀ n i (u : Fin n → ℕ),
  M ⟨n,i,u⟩ = N ⟨n,i,e ∘ u⟩

theorem tree_tape {X J : Type} [MeasurableSpace X] [Countable J]
    {F : X → (treeLang ℕ J).Structure ℕ} (h : Reading F) :
    ∃ g : X → Tape, Measurable g ∧ ∀ x y, Nonempty (Iso (F x) (F y)) ↔ TapeIso (g x) (g y) := by
  let R := (treeLang ℕ J).Relations
  let : ∀ n, Encodable (R n) := fun n => Encodable.ofCountable _
  let g : X → Tape := fun x ⟨n,i,u⟩ =>
    if ∃ r : R n, Encodable.encode r = i ∧ rel (F x) r u then true else false
  have bit (x : X) (n : ℕ) (i : ℕ) (u : Fin n → ℕ) :
      g x ⟨n,i,u⟩ = true ↔ ∃ r : R n, Encodable.encode r = i ∧ rel (F x) r u := by simp [g]
  refine ⟨g, measurable_pi_iff.mpr ?_, fun x y => ?_⟩
  · rintro ⟨n,i,u⟩
    refine Measurable.ite (Measurable.exists fun r : R n =>
      Measurable.and measurable_const ?_).setOf measurable_const measurable_const
    exact h.relation u r (fun j => .var j)
  constructor
  · rintro ⟨e⟩
    refine ⟨@Language.Equiv.toEquiv _ _ _ (F x) (F y) e, fun n i u => ?_⟩
    rw [Bool.eq_iff_iff, bit, bit]
    exact exists_congr fun r => and_congr_right fun _ =>
      (@Language.Equiv.map_rel' _ _ _ (F x) (F y) e n r u).symm
  · rintro ⟨e,he⟩
    refine ⟨@Language.Equiv.mk _ _ _ (F x) (F y) e (fun {_} f => Empty.elim f) ?_⟩
    intro n r u
    have hr := Bool.eq_iff_iff.mp (he n (Encodable.encode r) u)
    change rel (F y) r (e ∘ u) ↔ rel (F x) r u
    simpa only [bit, Encodable.encode_injective.eq_iff, exists_eq_left] using hr.symm

theorem tape_reading {f : Rows → Tape} (h : Measurable f) :
    ∃ (L : Language.{0,0}) (_ : ∀ k, Countable (L.Functions k))
      (_ : ∀ k, Countable (L.Relations k)) (M : Rows → L.Structure ℕ),
      Reading M ∧ ∀ x y, isoRows M x y ↔ TapeIso (f x) (f y) := by
  let L : Language.{0,0} := ⟨fun _ => Empty, fun _ => ℕ⟩
  let M : Rows → L.Structure ℕ := fun x =>
    ⟨fun {_} r => Empty.elim r, fun {k} i u => f x ⟨k,i,u⟩ = true⟩
  refine ⟨L, fun _ => inferInstanceAs (Countable Empty), fun _ => inferInstanceAs (Countable ℕ),
    M, ?_, fun x y => ?_⟩
  · refine Measurable.prodMk (measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun r =>
      Empty.elim r) (measurable_pi_iff.mpr fun n => measurable_pi_iff.mpr fun i =>
        measurable_pi_iff.mpr fun u => ?_)
    exact ((measurable_pi_apply (⟨n,i,u⟩ : Σ k : ℕ, ℕ × (Fin k → ℕ))).comp h).eq measurable_const
  constructor
  · rintro ⟨e⟩
    exact ⟨@Language.Equiv.toEquiv _ _ _ (M x) (M y) e, fun n i u =>
      Bool.eq_iff_iff.mpr (@Language.Equiv.map_rel' _ _ _ (M x) (M y) e n i u).symm⟩
  · rintro ⟨e,he⟩
    exact ⟨@Language.Equiv.mk _ _ _ (M x) (M y) e (fun {_} r => Empty.elim r)
      (fun {n} i u => (Bool.eq_iff_iff.mp (he n i u)).symm)⟩

end SingleRows
