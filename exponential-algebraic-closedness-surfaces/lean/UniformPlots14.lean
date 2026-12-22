module
public import UniformSlots14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Kit14 Geo Trace14 ManyCapture14 Capture14 SurfaceCount VectorPivot14
variable {I J : Type} {p n K : ℕ} {flag : Bool}
def active (D : J→Bank b 2 n) (m r B : ℕ) (Z : (I→ℝ)→ℝ→Space n→Prop)
    (c : (I→ℝ)→ℝ→Kit14.Slots D K→ℝ) (v : Fin K × J) (x : I→ℝ) (t : ℝ) :=
  Admissible (D v.2) m r B Z x t (Kit14.slot (c x t) v.1 v.2)

theorem active_form [Fintype J] (D : J→Bank b 2 n) (m r B : ℕ)
    {Z : (I→ℝ)→ℝ→Space n→Prop} (hZ : VectorRel b Z)
    {c : (I→ℝ)→ℝ→Kit14.Slots D K→ℝ} (hc : ∀i, MapR b (fun x t=>c x t i)) (v : Fin K × J) :
    Test b (active D m r B Z c v) := by
  intro α U x t hx ht
  classical
  let S := Kit14.Slots D K
  let A := Fintype.card S
  let e := Fintype.equivFin S
  apply plug_slots hc hx ht (fun a q=>Admissible (D v.2) m r B Z (x a) (t a) (Kit14.slot q v.1 v.2))
  apply admissible_form (D v.2) m r B hZ
  · exact fun i=>old (hx i) A
  · exact old ht A
  exact fun i=>freshV b U A (e ⟨v,i⟩)

/-- Uniformly definable 3-dimensional plots of the actual selected planar
slices. Correctness and genuine C^m/mixed bounds hold in the entire active
transverse slice. Joint C^m is not inferred from separate smoothness. -/
theorem selected_plots [Fintype I] [NeZero n] (un : Tameness b)
    {F : (Option I→ℝ)→Set (Space 2)} (hF : Format b F)
    {f : VectorPivot14.Map (Option I) n} (hf : Encoded b f) (m r : ℕ) :
    ∃ (L B : ℕ) (g : Fin L→ (I→ℝ)→Space 3→Space n) (act : Fin L→(I→ℝ)→ℝ→Prop),
    (∀ i j, SliceGraph b (fun x w=>g i x w j)) ∧ (∀ i, Test b (act i)) ∧
    (∀ x t, Valid F f (Exact14.field x t) → ∀z,Kit14.sliceImage F f x t z →
      ∃i,act i x t ∧ ∃u,cube u ∧ g i x (Local.put t u)=z) ∧
    ∀i x t, act i x t →
      (∀u,cube u → Kit14.sliceImage F f x t (g i x (Local.put t u))) ∧
      (∀u,cube u → ContDiffAt ℝ m (fun v:Space 2=>g i x (Local.put t v)) u) ∧
      (∀j (a:Index 2), (∀k,a k≤r) → ∀u,cube u →
        |SurfaceSigns.mixed (fun v:Space 2=>g i x (Local.put t v) j) (ManyJet14.letters 2 a) u|≤B) := by
  classical
  obtain ⟨K,B,N,D,c,hc,H⟩ := selected_planar un hF hf m r
  let e := Fintype.equivFin (Fin K × Fin N)
  refine ⟨_,B,fun i=>Kit14.weave D c (e.symm i), fun i=>active D m r B _ c (e.symm i),
    fun i j=>weave_form D hc _ j, fun i=>active_form D m r B (slice_image_rel hF hf) hc _,?_,?_⟩
  · intro x t h z hz
    obtain ⟨i,hi,u,hu,equ⟩ := H x t h z hz
    refine ⟨e i,?_,u,hu,?_⟩
    · change active D m r B _ c (e.symm (e i)) x t
      rw [e.symm_apply_apply]; exact hi
    change Kit14.weave D c (e.symm (e i)) x (Local.put t u)=z
    rw [e.symm_apply_apply];exact equ
  intro i x t h
  exact ⟨h.2, certificate_smooth _ h.1, fun j a ha u hu=>certificate_mixed _ h.1 j ha hu⟩
end EAC.ResultI.Count.HP.Uniform.Tame14
