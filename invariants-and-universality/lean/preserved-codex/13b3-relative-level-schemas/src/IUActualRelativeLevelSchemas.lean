import IUActualIndiscernibleRelativeHulls

/-!
# Finite-parameter schemes at a relative level

The only hierarchy input is the public LevelObservation. The elementary
subdomain and target always use the same predicate A. A guarded trace on
the smaller domain enters its successor and hence the target.
-/

namespace IU.CardinalFoundation.Relative
open FirstOrder FirstOrder.Language Mark IndiscernibleTerms
universe u
noncomputable section

variable {A X Y : ZFSet.{u}} {m : ℕ} {κ : Cardinal.{u}} {γ i : Ordinal.{u}}
  {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}

namespace Schemas

/-- Free coordinates are y, d, then the original parameters. -/
def restricted (φ : language.Formula (Fin (m + 1))) : language.Formula (Fin (m + 2)) :=
  Relations.formula₂ (L := language) Rel.mem (.var 0) (.var 1) ⊓
    φ.relabel (Fin.cons 0 (fun j : Fin m => j.succ.succ))

theorem realize_restricted (A : ZFSet.{u}) (φ : language.Formula (Fin (m + 1)))
    (y d : X) (p : Fin m → ↥X) :
    letI := structureOn A X
    (restricted φ).Realize (Fin.cons y (Fin.cons d p)) ↔
      y.val ∈ d.val ∧ φ.Realize (Fin.cons y p) := by
  let := structureOn A X
  rw [restricted, Formula.realize_inf, Formula.realize_rel₂, Formula.realize_relabel]
  have e : Fin.cons y (Fin.cons d p) ∘
      Fin.cons (α := fun _ => Fin (m + 2)) 0 (fun j : Fin m => j.succ.succ) =
      Fin.cons y p := by
    funext j
    cases j using Fin.cases <;> simp
  rw [e]
  rfl

/-- Before binding x the coordinates are y, x, d, then the parameters. -/
def imageTest (ψ : language.Formula (Fin (m + 2))) : language.Formula (Fin (m + 2)) :=
  existsSecond (Relations.formula₂ (L := language) Rel.mem (.var 1) (.var 2) ⊓
    ψ.relabel (Fin.cons 0 (Fin.cons 1 (fun j : Fin m => j.succ.succ.succ))))

theorem realize_imageTest (A : ZFSet.{u}) (ψ : language.Formula (Fin (m + 2)))
    (y d : X) (p : Fin m → ↥X) :
    letI := structureOn A X
    (imageTest ψ).Realize (Fin.cons y (Fin.cons d p)) ↔
      ∃ x : X, x.val ∈ d.val ∧ ψ.Realize (Fin.cons y (Fin.cons x p)) := by
  let := structureOn A X
  rw [imageTest, realize_existsSecond]
  refine exists_congr fun x => ?_
  rw [Formula.realize_inf, Formula.realize_rel₂, Formula.realize_relabel]
  have e : Fin.cons y (Fin.cons x (Fin.cons d p)) ∘
      Fin.cons (α := fun _ => Fin (m + 3)) 0 (Fin.cons 1 (fun j : Fin m => j.succ.succ.succ)) =
      Fin.cons y (Fin.cons x p) := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> simp
  rw [e]
  rfl

/-- Quantify the leading coordinate while fixing all the others. -/
def hasOutput (φ : language.Formula (Fin (m + 1))) : language.Formula (Fin m) :=
  (φ.relabel (Fin.cons (α := fun _ => Fin m ⊕ Unit) (.inr ()) Sum.inl)).iExs Unit

theorem realize_hasOutput {M : Type*} [language.Structure M]
    (φ : language.Formula (Fin (m + 1))) (v : Fin m → M) :
    (hasOutput φ).Realize v ↔ ∃ z : M, φ.Realize (Fin.cons z v) := by
  simp only [hasOutput, Formula.realize_iExs, Formula.realize_relabel, Fin.comp_cons,
    Sum.elim_inr, Sum.elim_comp_inl]
  exact ⟨fun ⟨w, h⟩ => ⟨w (), h⟩, fun ⟨z, h⟩ => ⟨fun _ => z, h⟩⟩

theorem witness (e : Elementary A Y A X) (φ : language.Formula (Fin (m + 1)))
    (v : Fin m → ↥X) (hv : ∀ a, (v a).val ∈ Y) :
    letI := structureOn A X
    (∃ z : X, φ.Realize (Fin.cons z v)) →
      ∃ z : X, z.val ∈ Y ∧ φ.Realize (Fin.cons z v) := by
  let := structureOn A X
  let := structureOn A Y
  obtain ⟨sub, he⟩ := e
  let w : Fin m → ↥Y := fun j => ⟨_, hv j⟩
  have eq : inclusion sub ∘ w = v := rfl
  have h := he (hasOutput φ) w
  rw [eq, realize_hasOutput, realize_hasOutput] at h
  intro hex
  obtain ⟨z, hz⟩ := h.mp hex
  have t := (he φ (Fin.cons z w)).mpr hz
  rw [Fin.comp_cons, eq] at t
  exact ⟨_, z.property, t⟩

/-- The restricted trace is an actual member of the successor, even when
the domain of the test or its extension is empty. -/
theorem trace (H : LevelObservation level) (hi : i + 1 < κ.ord)
    (e : Elementary A (level A i) A (level A κ.ord))
    (φ : language.Formula (Fin (m + 1))) (v : Fin m → ↥(level A κ.ord))
    (hv : ∀ a, (v a).val ∈ level A i) :
    letI := structureOn A (level A κ.ord)
    ∃ s : level A κ.ord, ∀ y : level A κ.ord,
      y.val ∈ s.val ↔ y.val ∈ level A i ∧ φ.Realize (Fin.cons y v) := by
  let := structureOn A (level A κ.ord)
  let := structureOn A (level A i)
  obtain ⟨sub, he⟩ := e
  let w : Fin m → ↥(level A i) := fun j => ⟨_, hv j⟩
  have eq : inclusion sub ∘ w = v := rfl
  obtain ⟨s, ss, hs⟩ := subset_by_formula A (level A i) φ w
  have hm := (H.succ A i s).mpr ⟨ss, m, φ, w, hs⟩
  refine ⟨⟨_, H.monotone A hi.le hm⟩, fun y => ?_⟩
  have aux (hy : y.val ∈ level A i) :
      y.val ∈ s ↔ φ.Realize (Fin.cons y v) := by
    let z : level A i := ⟨y.val, hy⟩
    have t := he φ (Fin.cons z w)
    rw [Fin.comp_cons, eq] at t
    exact (hs z).trans t.symm
  exact ⟨fun h => ⟨ss h, (aux (ss h)).mp h⟩, fun h => (aux h.1).mpr h.2⟩

end Schemas

namespace LevelObservation

variable (H : LevelObservation level) (hκ : κ.IsInaccessible)
  (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
  (hA : A ⊆ γ.toZFSet) (hγ : γ < κ.ord)

include H hκ good hA hγ in
theorem finite_parameter_cut (d : level A κ.ord) (p : Fin m → ↥(level A κ.ord)) :
    ∃ i : Ordinal.{u}, i + 1 < κ.ord ∧ γ < i ∧ d.val ∈ level A i ∧
      (∀ j, (p j).val ∈ level A i) ∧ Elementary A (level A i) A (level A κ.ord) := by
  have lim := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  obtain ⟨a, ha, hd⟩ := (H.limit_iff A lim _).mp d.property
  choose b hb hp using fun j => (H.limit_iff A lim _).mp (p j).property
  let δ := max γ (max a (Finset.univ.sup b))
  have hδ : δ < κ.ord := max_lt hγ (max_lt ha
    ((Finset.sup_lt_iff (bot_le.trans_lt hγ)).mpr (fun j _ => hb j)))
  have hle : γ ≤ δ := le_max_left _ _
  obtain ⟨q, hq⟩ := H.early_points good
    (show A ⊆ δ.toZFSet from fun _ h => Ordinal.toZFSet_monotone hle (hA h)) hδ
  let c : Index.{u} := Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩
  let i := (q c).val.rank
  have hi : i < κ.ord := (H.toZFSet_mem_iff A).mp
    (by unfold i; rw [(hq.ord c).toZFSet_rank_eq]; exact (q c).property)
  have l : max a (Finset.univ.sup b) ≤ i := (le_max_right _ _).trans (hq.early c).le
  exact ⟨i, lim.add_one_lt hi, hle.trans_lt (hq.early c),
    H.monotone A ((le_max_left _ _).trans l) hd,
    fun j => H.monotone A ((Finset.le_sup (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans l)) (hp j), hq.elem c⟩

include H hκ hA hγ in
/-- The predicate is itself a member of the target level. -/
theorem bounded_predicate_mem : A ∈ level A κ.ord := by
  have sub : A ⊆ level A γ := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hA hx)
    exact (H.toZFSet_mem_iff A).mpr hb
  have eq : A ∩ level A γ = A :=
    ZFSet.ext fun _ => ZFSet.mem_inter.trans ⟨And.left, fun hx => ⟨hx, sub hx⟩⟩
  have h := H.predicate_mem_succ A γ
  rw [eq] at h
  exact H.monotone A ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ).le h

include H hκ good hA hγ

/-- Full first-order Separation on the given relative level. -/
theorem separation (d : level A κ.ord) (p : Fin m → ↥(level A κ.ord))
    (φ : language.Formula (Fin (m + 1))) :
    letI := structureOn A (level A κ.ord)
    ∃ s : level A κ.ord, ∀ y : level A κ.ord,
      y.val ∈ s.val ↔ y.val ∈ d.val ∧ φ.Realize (Fin.cons y p) := by
  let := structureOn A (level A κ.ord)
  obtain ⟨i, hi, _, hd, hp, e⟩ := H.finite_parameter_cut hκ good hA hγ d p
  have hv : ∀ a : Fin (m+1), (Fin.cons (α := fun _ => ↥(level A κ.ord)) d p a).val ∈ level A i := by
    intro a
    cases a using Fin.cases with
    | zero => exact hd
    | succ j => simpa using hp j
  obtain ⟨s, hs⟩ := Schemas.trace H hi e (Schemas.restricted φ) (Fin.cons d p) hv
  refine ⟨s, fun y => ?_⟩
  rw [hs, Schemas.realize_restricted]
  exact ⟨And.right, fun h => ⟨(H.transitive A i).mem_trans h.1 hd, h⟩⟩

/-- The image restricted to one earlier level contains a witness for every
input. All of its elements really occur as outputs in the target structure. -/
theorem bounded_collection (d : level A κ.ord) (p : Fin m → ↥(level A κ.ord))
    (ψ : language.Formula (Fin (m + 2))) :
    letI := structureOn A (level A κ.ord)
    (∀ x : level A κ.ord, x.val ∈ d.val →
      ∃ y : level A κ.ord, ψ.Realize (Fin.cons y (Fin.cons x p))) →
    ∃ i : Ordinal.{u}, i + 1 < κ.ord ∧ ∃ s : level A κ.ord,
      (∀ y : level A κ.ord, y.val ∈ s.val ↔ y.val ∈ level A i ∧
        ∃ x : level A κ.ord, x.val ∈ d.val ∧ ψ.Realize (Fin.cons y (Fin.cons x p))) ∧
      ∀ x : level A κ.ord, x.val ∈ d.val →
        ∃ y : level A κ.ord, y.val ∈ s.val ∧ ψ.Realize (Fin.cons y (Fin.cons x p)) := by
  let := structureOn A (level A κ.ord)
  intro total
  obtain ⟨i, hi, _, hd, hp, e⟩ := H.finite_parameter_cut hκ good hA hγ d p
  have hv (z : level A κ.ord) (hz : z.val ∈ level A i) :
      ∀ a : Fin (m+1), (Fin.cons (α := fun _ => ↥(level A κ.ord)) z p a).val ∈ level A i := by
    intro a
    cases a using Fin.cases with
    | zero => exact hz
    | succ j => simpa using hp j
  obtain ⟨s, hs⟩ := Schemas.trace H hi e (Schemas.imageTest ψ) (Fin.cons d p) (hv d hd)
  have spec (y : level A κ.ord) : y.val ∈ s.val ↔ y.val ∈ level A i ∧
      ∃ x : level A κ.ord, x.val ∈ d.val ∧ ψ.Realize (Fin.cons y (Fin.cons x p)) :=
    (hs y).trans (and_congr_right fun _ => Schemas.realize_imageTest A ψ y d p)
  refine ⟨i, hi, s, spec, fun x hx => ?_⟩
  have hx' := (H.transitive A i).mem_trans hx hd
  obtain ⟨y, hy, t⟩ := Schemas.witness e ψ (Fin.cons x p) (hv x hx') (total x hx)
  exact ⟨y, (spec y).mpr ⟨hy, x, hx, t⟩, t⟩

/-- Full first-order functional Replacement on the very same carrier. -/
theorem functional_replacement (d : level A κ.ord) (p : Fin m → ↥(level A κ.ord))
    (ψ : language.Formula (Fin (m + 2))) :
    letI := structureOn A (level A κ.ord)
    (∀ x : level A κ.ord, x.val ∈ d.val →
      ∃! y : level A κ.ord, ψ.Realize (Fin.cons y (Fin.cons x p))) →
    ∃ s : level A κ.ord, ∀ y : level A κ.ord, y.val ∈ s.val ↔
      ∃ x : level A κ.ord, x.val ∈ d.val ∧ ψ.Realize (Fin.cons y (Fin.cons x p)) := by
  let := structureOn A (level A κ.ord)
  intro total
  obtain ⟨_, _, s, spec, cover⟩ := H.bounded_collection hκ good hA hγ d p ψ
    (fun x hx => (total x hx).exists)
  refine ⟨s, fun y => ⟨fun hy => ((spec y).mp hy).2, ?_⟩⟩
  rintro ⟨x, hx, hy⟩
  obtain ⟨z, hz, t⟩ := cover x hx
  rwa [(total x hx).unique hy t]

end LevelObservation

end
end IU.CardinalFoundation.Relative
