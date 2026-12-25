import IURows
import IUIsoBP
import IUDiagram

/-! Apply §3.6.1 to the interleaved rows and pass from sections to one
residual set in the product. No representative is selected measurably. -/
open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop}
    {π : X n → Y} {c : Y → Table}

open scoped Classical in
noncomputable def observe (π : X n → Y) (c : Y → Table) (z : P n × Mat) : Table :=
  if h : Tower z.1 z.2 then c (π (readX z.1 z.2 h)) else fun _ => false

theorem observe_meas (hπ : Measurable π) (hc : Measurable c) : Measurable (observe π c) := by
  classical
  let U := {z : P n × Mat | Tower z.1 z.2}
  let read (z : U) := readX z.val.1 z.val.2 z.property
  have hr : Measurable read := Measurable.subtype_mk
    (measurable_subtype_coe.fst.prodMk (rows.continuous.measurable.comp measurable_subtype_coe.snd))
  exact (hc.comp (hπ.comp hr)).dite (measurable_const (a := fun _ => false)) tower_meas

theorem observe_constancy (single : SingleRows) (hπ : HomB E R π) (hc : Measurable c)
    (classifies : ∀ y z, R y z ↔ Iso (c y) (c z))
    {p : P n} (h : ∀ᵇ b, Tower p b) :
    ∃ a : Table, ∀ᵇ b : Mat, Iso (observe π c (p,b)) a := by
  refine single (fun b => observe π c (p,b))
    ((observe_meas hπ.1 hc).comp measurable_prodMk_left) ?_ ?_
  · intro b σ
    by_cases v : Tower p b
    · have w := (permTower σ).mpr v
      simp only [observe, dite_eq_left v, dite_eq_left w]
      exact (classifies _ _).mp (hπ.2 (permE σ v w))
    · have w := mt (permTower (p := p) (b := b) σ).mp v
      simp only [observe, dite_eq_right v, dite_eq_right w]
      exact isoEquiv.refl _
  · intro i
    filter_upwards [replaceGen h {i}] with z hz
    obtain ⟨v,w,e⟩ := hz
    simp only [observe, dite_eq_left v, dite_eq_left w]
    exact (classifies _ _).mp (hπ.2 e)

def RowAgree (π : X n → Y) (R : Y → Y → Prop) (p : P n) (b b' : Mat) :=
  ∃ (v : Tower p b) (w : Tower p b'), R (π (readX p b v)) (π (readX p b' w))

local instance : BorelSpace (P n) := Pi.borelSpace (X := fun _ : Fin n => Mat)
local instance : BorelSpace (Raw n) := Prod.borelSpace

theorem productAgreement (single : SingleRows) (hπ : HomB E R π) (cls : Classifiable R) :
    ∀ᵇ z : Raw n, RowAgree π R z.1 z.2.1 z.2.2 := by
  obtain ⟨c,hc,classifies⟩ := cls
  let left (z : Raw n) := (z.1,z.2.1)
  let right (z : Raw n) := (z.1,z.2.2)
  have ml : Measurable left := measurable_fst.prodMk measurable_snd.fst
  have mr : Measurable right := measurable_fst.prodMk measurable_snd.snd
  let A := {z : Raw n | Iso (observe π c (left z)) (observe π c (right z))}
  have m := observe_meas hπ.1 hc
  have bp : BaireMeasurableSet A := iso_baire (m.comp ml) (m.comp mr)
  have sec : ∀ᵇ p : P n, ∀ᵇ b, Tower p b := TauCeti.curry_le_residual tower_gen
  have both {Z : Mat → Prop} (h : ∀ᵇ b, Z b) : ∀ᵇ z : Mat × Mat, Z z.1 ∧ Z z.2 :=
    ((tendsto_residual_of_isOpenMap continuous_fst isOpenMap_fst).eventually h).and
     ((tendsto_residual_of_isOpenMap continuous_snd isOpenMap_snd).eventually h)
  have ha : A ∈ residual (Raw n) := by
    apply bp.eventually_eventually_left_iff_mem_residual.mp
    filter_upwards [sec] with p hp
    obtain ⟨a,hs⟩ := observe_constancy single hπ hc classifies hp
    exact (both hs).mono fun _ hz => isoEquiv.trans hz.1 (isoEquiv.symm hz.2)
  have valid : ∀ᵇ z : Raw n, Tower z.1 z.2.1 ∧ Tower z.1 z.2.2 := by
    have b : BaireMeasurableSet {z : Raw n | Tower z.1 z.2.1 ∧ Tower z.1 z.2.2} :=
      ((tower_meas.preimage ml).inter (tower_meas.preimage mr)).baireMeasurableSet
    exact b.eventually_eventually_left_iff_mem_residual.mp (sec.mono fun _ h => both h)
  filter_upwards [valid,ha] with z hz he
  refine ⟨hz.1,hz.2,(classifies _ _).mpr ?_⟩
  change Iso (observe π c (z.1,z.2.1)) (observe π c (z.1,z.2.2)) at he
  simpa only [observe,dite_eq_left hz.1,dite_eq_left hz.2] using he

end InvariantsUniversality.ShaniFilter
