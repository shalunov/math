module
public import HorizontalTransfer14
public import GenericJoint14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo Capture14 Trace14 SurfaceCount SurfaceSigns
variable {I α : Type} {p : ℕ} {b : Bool}
def IsCap (f : (I→ℝ)→Space (p+1)→ℝ) (x : I→ℝ) (t B : ℝ) :=
  ∀v, cube v → (xder (f x) t v)^2 ≤ B

theorem cap_form {f : (I→ℝ)→Space (p+1)→ℝ} (hf : SliceGraph b f) :
    SlotRel b (S:=Unit) (fun x t w => IsCap f x t (w ())) := by
  intro α U x t q hx ht hq
  apply all_vec
  refine imp (cube_formula (freshV b U p)) ?_
  apply plug_der hf (fun i=>old (hx i) p) (old ht p) (freshV b U p)
    (fun a v=>v^2≤q a.1 ())
  exact (lt (w (old (hq ()) p)) (sq_term (fresh b _))).neg.congr fun _=>not_lt

theorem cap_test {f : (I→ℝ)→Space (p+1)→ℝ} (hf : SliceGraph b f) :
    Test b (fun x t => BddAbove (values (f x) t)) := by
  intro α U x t hx ht
  apply (ex (fun a B=>IsCap f (x a) (t a) B) ?_).congr
  · intro a;constructor
    · rintro ⟨B,h⟩;exact ⟨B,fun w ⟨v,hv,e⟩=>e ▸ h v hv⟩
    rintro ⟨B,h⟩;exact ⟨B,fun v hv=>h ⟨v,hv,rfl⟩⟩
  exact cap_form hf (wv hx) (w ht) (v:=fun z _=>Local.readV z.2 0) (fun _=>fresh b U)

/-- A single finite, mutually uniform list of horizontal exceptions suffices
for local boundedness of any definable fibrewise-bounded horizontal slope.
Neither a formula for its supremum nor attained fibre maxima are required. -/
theorem locally_capped [Fintype I] (un : Scalar b) {f : (I→ℝ)→Space (p+1)→ℝ} (hf : SliceGraph b f) :
    Away (fun x t=>BddAbove (values (f x) t) → ∃M:ℕ,∀ᶠ s in 𝓝 t, ∀v,cube v→ |xder (f x) s v|≤M) := by
  obtain ⟨q,hq,sel⟩ := choose_slots un (R:=fun x t (v : Unit→ℝ)=>IsCap f x t (v ())) (cap_form hf)
  obtain ⟨K,H⟩ := (cuts un (P:=fun x t=>BddAbove (values (f x) t)) (cap_test hf)).both (Uniform.regular un (F:=fun x t=>q x t ()) (hq ()))
  refine ⟨K,fun x=>?_⟩
  obtain ⟨S,hs,out⟩ := H x
  refine ⟨S,hs,fun t ht hb=>?_⟩
  obtain ⟨split,dr⟩ := out t ht
  have near := FibreJoint14.local_active split hb
  obtain ⟨M,hM⟩ := exists_nat_ge (|q x t ()|+2)
  refine ⟨M,?_⟩
  have hlt : ∀ᶠ s in 𝓝 t, q x s () < q x t ()+1 :=
    dr.continuousAt.tendsto.eventually (gt_mem_nhds (by linarith))
  filter_upwards [near,hlt] with s hs hlt
  obtain ⟨B,hB⟩ := hs
  have hh := sel x s ⟨fun _=>B,fun v hv=>hB ⟨v,hv,rfl⟩⟩
  intro v hv
  have h := hh v hv
  have hm : 1≤(M:ℝ) := by linarith [abs_nonneg (q x t ())]
  nlinarith [sq_abs (xder (f x) s v),le_abs_self (q x t ()),sq_nonneg (|xder (f x) s v|-1)]
end EAC.ResultI.Count.HP.Uniform.ManyCapture14
