module
public import UniformCertificate14
public import FibreCertificate14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Kit14 Geo Trace14 ManyCapture14 Capture14 SurfaceCount VectorPivot14

def Admissible (D : Bank b p n) (m r B : ℕ) (Z : (I→ℝ)→ℝ→Space n→Prop) x t q :=
  Certificate D m r B q ∧ ∀v,cube v → Z x t (D.eval q v)

theorem admissible_form (D : Bank b p n) (m r B : ℕ) {Z : (I→ℝ)→ℝ→Space n→Prop}
    (hZ : VectorRel b Z) : SlotRel b (Admissible D m r B Z) := by
  intro α U x t q hx ht hq
  exact (certificate_form D m r B hq).conj (contained_form D hZ hx ht hq)

/-- Actual application to the existing finite formula planar atlas, with one
common set of definable slots chosen before all basepoint values. For each
covered point, the selected chart has the genuine smooth/mixed certificate
on the ENTIRE transverse square, all of which is in the exact fibre. -/
theorem select_guards [Fintype I] (un : Tameness b) (m r k K B : ℕ) (hm : m<k) (hr : r<k)
    {Z : (I→ℝ)→ℝ→Space n→Prop} (hZ : VectorRel b Z)
    {M : Set (Space 2→Space n)} (hM : Catalogue b M) :
    ∃ (N : ℕ) (D : Fin N→Bank b 2 n) (c : (I→ℝ)→ℝ→Kit14.Slots D K→ℝ),
    (∀i, MapR b (fun x t => c x t i)) ∧ ∀x t,
      Guard M k K B {z|Z x t z} → Kit14.Covers D K Z (fun j => Admissible (D j) m r B Z) x t (c x t) := by
  obtain ⟨N,D,hD⟩ := hM
  obtain ⟨c,hc,H⟩ := select_atlas un.scalar D K hZ (fun j => admissible_form (D j) m r B hZ)
  refine ⟨N,D,c,hc,fun x t hg => H x t ?_⟩
  obtain ⟨G,gj,hh⟩ := hg
  refine ⟨G,fun z hz => ?_⟩
  obtain ⟨i,hi,inside,u,hu,eu⟩ := hh z hz
  obtain ⟨j,q,eq⟩ := hD _ hi
  have jets : ∀a,JetBound k B (fun v => (D j).eval q v a) := by rw [eq];exact gj i
  refine ⟨i,j,q,⟨certificate_of_jets _ hm hr jets,?_⟩,eq,u,hu,eu⟩
  rw [eq];exact inside

end EAC.ResultI.Count.HP.Uniform.Tame14
