import Bridge922
import IU923Refinement

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

open TypicalConstantSelection (FieldInvariant LightfaceDelta11 Hyperarithmetic)

theorem cp_prod (p : W × X) : IU923.cp p = prod p.1 p.2 := rfl

theorem col_pair (i m k : ℕ) :
    IU923.col (pair i (column m k)) = pair i m := by
  simp [IU923.col,column]

theorem source_slot (q : Q) (i j : ℕ) : IU923.sourceCol q i j = slot q i j := rfl

theorem same_fill (q : Q) : IU923.fill q = fill q := by
  funext x i j
  simp only [IU923.fill,fill,source_slot]

theorem overlay_extend (q p : Q) : IU923.overlay q p = extend q p := by
  funext i j
  simp only [IU923.overlay,extend,source_slot]
  cases q i j <;> rfl

theorem legal_iff (q : Q) : IU923.legal q ↔ Condition q := by
  refine ⟨fun h i m k => ?_,fun h => free_inf h⟩
  obtain ⟨j,e,hj⟩ := (h i m).exists_notMem_finite (Set.finite_lt_nat k)
  exact ⟨j,le_of_not_gt hj,e⟩

theorem rows (x z : W) : F x z ↔ IU923.F x z := F_window x z

theorem fits_iff (q : Q) (x : W) : IU923.fits q x ↔ x ∈ Ext q := by
  constructor
  · intro h i j
    cases e : q i j with
    | none => exact .inl rfl
    | some b => exact .inr (by rw [h i j b e])
  intro h i j b hb
  rcases h i j with e | e
  · simp [e] at hb
  exact Option.some.inj (e.symm.trans hb)

theorem same_D (q : Q) (x : W) : IU923.D q x ↔ x ∈ D q := by
  change (∃ z, IU923.F x z ∧ IU923.fits q z) ↔ _
  simp only [saturation,← rows,fits_iff,and_comm]

theorem exact_below {r q : Q} (h : IU923.extendsQ r q) : Below r q := by
  refine fun i => ⟨0,fun j _ => ?_⟩
  cases e : q i j with
  | none => exact .inl rfl
  | some b => exact .inr (h i j b e)

theorem below_iff (r q : Q) :
    Below r q ↔ ∀ i, {j | ∃ b, q i j = some b ∧ r i j ≠ some b}.Finite := by
  constructor
  · intro h i
    obtain ⟨k,hk⟩ := h i
    apply (Set.finite_lt_nat k).subset
    rintro j ⟨b,e,f⟩
    exact lt_of_not_ge fun g => (hk j g).elim (fun a => by simp [a] at e)
      (fun a => f (a.trans e))
  intro h i
  obtain ⟨k,hk⟩ := (h i).bddAbove
  refine ⟨k+1,fun j hj => ?_⟩
  cases e : q i j with
  | none => exact .inl rfl
  | some b => exact .inr (by_contra fun f => (not_le.mpr hj) (hk (show j ∈
      {u | ∃ v, q i u = some v ∧ r i u ≠ some v} from ⟨b,e,f⟩)))

def large (P : Set (W × X)) : Prop :=
  (∃ μ : Measure X, eff μ ∧ ∀ w, 0 < μ (Prod.mk w ⁻¹' P)) ∨
  (∀ w, ¬IsMeagre (Prod.mk w ⁻¹' P)) ∨
  (∀ w, (Prod.mk w ⁻¹' P).Nonempty ∧ IsSigmaCompact (Prod.mk w ⁻¹' P))

def answer (P : Set (W × X)) (r : Q) (y : X) : Prop :=
  Condition r ∧ JPCube.Hyperarithmetic (mask r) ∧
    (∃ n, Decodes n r ∧ GraphCode (packIndex n) (tags r)) ∧
    Hyperarithmetic y ∧ delta (fun _ z => y = z) ∧ ∀ w ∈ D r, (w,y) ∈ P

variable {P : Set (W × X)}

theorem stage {q : Q} (hq : Condition q) (hh : JPCube.Hyperarithmetic (mask q))
    (he : LightfaceDelta11 P) (hi : FieldInvariant TypicalConstantSelection.F P)
    (hg : large P) :
    ∃ r y, IU923.extendsQ r q ∧ Below r q ∧ answer P r y := by
  have step := IU923.printed_refinement_9_2_3 q (fun w => Prod.mk w ⁻¹' P)
    ((legal_iff q).mpr hq) ((hyp_mask_iff q).mpr hh) hi (field_light he)
  obtain ⟨r,y,hr,ht,hm,hy,hw⟩ := step (by
    rcases hg with ⟨μ,hu,hp⟩ | h
    · exact .inl ⟨μ,law_of_eff hu,hp⟩
    exact .inr h)
  have m := (hyp_mask_iff r).mp hm
  have a := hyp_point hy
  exact ⟨r,y,ht,exact_below ht,(legal_iff r).mp hr,m,mask_indices m,a,point_delta a,
    fun w h => hw w ((same_D r w).mpr h)⟩

theorem stage_after_history {L : ℕ → Q} (hc : Chain L) (hl : ∀ i, Condition (L i))
    (hh : JPCube.Hyperarithmetic (bank L))
    (he : LightfaceDelta11 P) (hi : FieldInvariant TypicalConstantSelection.F P)
    (hg : large P) :
    ∃ r y, (∀ i, Below r (L i)) ∧ answer P r y := by
  obtain ⟨r,y,_,hr,ha⟩ := stage (lower_condition hc hl) (lower_hyp hh) he hi hg
  exact ⟨r,y,fun i => hr.trans (lower_below hc hl i),ha⟩

end IU922
