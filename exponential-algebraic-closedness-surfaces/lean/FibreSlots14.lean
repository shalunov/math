module
public import SelectedKit14
public import FibreCertificate14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Kit14
open Geo Trace14 ManyCapture14 Capture14 SurfaceCount VectorPivot14

theorem contained_form (D : Bank flag p n) {Z : (I→ℝ)→ℝ→Space n→Prop} (hZ : VectorRel flag Z) :
    SlotRel flag (fun x t q => ∀v,cube v → Z x t (D.eval q v)) := by
  intro α U x t q hx ht hq
  apply all_vec
  apply imp (ManyCapture14.cube_formula (freshV flag U p))
  let X := fun a : α × Point p => x a.1
  let T := fun a : α × Point p => t a.1
  let Q := fun a : α × Point p => q a.1
  let V := fun a : α × Point p => Local.readV a.2
  apply (exV (fun (a : α × Point p) z => (∀j,D.eval (Q a) (V a) j=z j) ∧ Z (X a) (T a) z) ?_).congr
  · intro a
    constructor
    · rintro ⟨z,he,hz⟩;exact funext he ▸ hz
    exact fun h => ⟨_,fun _ => rfl,h⟩
  refine (Form.all _ fun j => D.form j (x:=fun a => Q a.1) (fun i => old (old (hq i) p) n)
    (z:=fun a => V a.1) (fun i => old (freshV flag U p i) n) (freshV flag _ n j)).conj ?_
  exact hZ (fun i => old (old (hx i) p) n) (old (old ht p) n) (freshV flag _ n)

def Admissible (D : Bank true 2 n) (m r B : ℕ) (Z : (I→ℝ)→ℝ→Space n→Prop) x t q :=
  Certificate D m r B q ∧ ∀v,cube v → Z x t (D.eval q v)

theorem admissible_form (D : Bank true 2 n) (m r B : ℕ) {Z : (I→ℝ)→ℝ→Space n→Prop}
    (hZ : VectorRel true Z) : SlotRel true (Admissible D m r B Z) := by
  intro α U x t q hx ht hq
  exact (certificate_form D m r B hq).conj (contained_form D hZ hx ht hq)

/-- Actual application to the existing finite formula planar atlas, with one
common set of definable slots chosen before all basepoint values. For each
covered point, the selected chart has the genuine smooth/mixed certificate
on the ENTIRE transverse square, all of which is in the exact fibre. -/
theorem select_guards [Fintype I] (un : Local.Unary) (m r k K B : ℕ) (hm : m<k) (hr : r<k)
    {Z : (I→ℝ)→ℝ→Space n→Prop} (hZ : VectorRel true Z)
    {M : Set (Space 2→Space n)} (hM : Catalogue true M) :
    ∃ (N : ℕ) (D : Fin N→Bank true 2 n) (c : (I→ℝ)→ℝ→Slots D K→ℝ),
    (∀i, MapR true (fun x t => c x t i)) ∧ ∀x t,
      Guard M k K B {z|Z x t z} → Covers D K Z (fun j => Admissible (D j) m r B Z) x t (c x t) := by
  obtain ⟨N,D,hD⟩ := hM
  obtain ⟨c,hc,H⟩ := select_atlas (of_unary un) D K hZ (fun j => admissible_form (D j) m r B hZ)
  refine ⟨N,D,c,hc,fun x t hg => H x t ?_⟩
  obtain ⟨G,gj,hh⟩ := hg
  refine ⟨G,fun z hz => ?_⟩
  obtain ⟨i,hi,inside,u,hu,eu⟩ := hh z hz
  obtain ⟨j,q,eq⟩ := hD _ hi
  have jets : ∀a,JetBound k B (fun v => (D j).eval q v a) := by rw [eq];exact gj i
  refine ⟨i,j,q,⟨certificate_of_jets _ hm hr jets,?_⟩,eq,u,hu,eu⟩
  rw [eq];exact inside

end EAC.ResultI.Count.HP.Uniform.Kit14
