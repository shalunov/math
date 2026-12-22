module
public import LeafClosure14
public import LocalHorizontalCap14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.FibreJoint14
open Geo SurfaceSigns ManyJet14 HorizontalChain14 ManyCapture14 Capture14
variable {p : ℕ} {I : Type} [Fintype I] {b : Bool}
theorem head_path {f : Space (p+1)→ℝ} {s : ℝ} {v : Space p} (h : DifferentiableAt ℝ f (Local.put s v)) :
    HasDerivAt (fun t=>f (Local.put t v)) (xder f s v) s := by
  have e := (update_deriv (Local.put s v) 0 s)
  have en : Function.update (Local.put s v) 0 = (fun t => Local.put t v) := funext fun t => head_update s t v
  have hh := (h.hasFDerivAt.comp_hasDerivAt s (by simpa only [en] using e :
    HasDerivAt (fun t=>Local.put t v) (SurfaceSigns.axis 0) s))
  change HasDerivAt _ (delta 0 f (Local.put s v)) _
  rwa [delta_eq_part h]
theorem bounded_row_vals {k B : ℕ} {f : Space (p+1) → ℝ} {s : ℝ} (h : Bounded k B f s) (hk : 1≤k)
    {v : Space p} (hv : cube v) :
    |f (Local.put s v)| ≤ B ∧ ∀j:Fin p, |delta j.succ f (Local.put s v)| ≤ B := by
  constructor
  · have H := h.2 0 (fun _ => Nat.zero_le _) _ hv;simpa only [tab_zero,leaf] using H
  intro j
  have H := h.2 (bump 0 j) (fun i => by simp [bump];split <;> omega) _ hv
  simpa only [tab,leaf,row_single] using H

theorem entry_step (un : Scalar b) {f : (I→ℝ)→Space (p+1)→ℝ} (hf : SurfaceCount.SliceGraph b f) :
    Away (fun x t => unit t → LocalTable 3 (f x) t →
      (∀ᶠ s in 𝓝 t,∀v,cube v → HasDerivAt (fun s=>f x (Local.put s v)) (xder (f x) s v) s) ∧
      ∃B:ℕ, ∀ᶠ s in 𝓝 t, ∀v,cube v → |xder (f x) s v|≤B) := by
  obtain ⟨K,H⟩ := (away_near (local_diff un hf)).both (cap_local un hf)
  refine ⟨K,fun x => ?_⟩
  obtain ⟨e,he,E⟩ := H x
  refine ⟨e,he,?_⟩
  intro t ht hu hloc
  obtain ⟨reg,cap⟩ := E t ht
  have ds : ∀ᶠ s in 𝓝 t,∀v,cube v→DifferentiableAt ℝ (f x) (Local.put s v) := by
    filter_upwards [reg,local_eventually hloc,isOpen_Ioo.mem_nhds hu] with s h1 h2 h3
    exact h1 h3 h2
  obtain ⟨B,Ht⟩ := hloc
  refine ⟨ds.mono (fun _ hh v hv => head_path (hh v hv)),cap hu ⟨B,B,?_⟩⟩
  filter_upwards [ds,Ht] with s d h
  intro v hv
  have e := bounded_row_vals h (by decide) hv
  exact ⟨e.1,d v hv,e.2⟩
theorem row_zero (f : Space (p+1)→ℝ) : row f 0 = f := by simp [row,letters_zero,SurfaceSigns.mixed]
theorem horizontal_step (un : Scalar b) {f : (I→ℝ)→Space (p+1)→ℝ} (hf : SurfaceCount.SliceGraph b f) (k : ℕ) :
    Away (fun x t => unit t → LocalTable (k+6) (f x) t → LocalTable k (delta 0 (f x)) t) := by
  classical
  let J := Fin p → Fin (k+3)
  let idx (j : J) : Index p := fun i => (j i).val
  obtain ⟨K,H⟩ := Away.all (fun j : J => entry_step un (f:=fun x => row (f x) (idx j)) (row_form hf _))
  refine ⟨K,fun x => ?_⟩
  obtain ⟨e,he,E⟩ := H x
  refine ⟨e,he,?_⟩
  intro t ht hu hh
  obtain ⟨B,hb⟩ := hh
  have sub (j : J) : LocalTable 3 (row (f x) (idx j)) t := by
    exact ⟨B,hb.mono (fun s h => shift_bounded h _ (by omega) (fun i => by
      have := (j i).isLt;dsimp [idx];omega))⟩
  have good (j : J) := E t ht j hu (sub j)
  choose C hC using fun j : J => (good j).2
  obtain ⟨L,hL⟩ := Finite.bddAbove_range C
  have d := eventually_all.mpr (fun j : J => (good j).1)
  have bnd := eventually_all.mpr hC
  let T := tab (f x)
  let D (s : ℝ) (a : Index p) (v : Space p) := xder (row (f x) a) s v
  have apply' : ∀ᶠ s in 𝓝 t, ∀a,(∀i,a i≤k+2) → ∀v,cube v →
      HasDerivAt (fun u=>T u a v) (D s a v) s := by
    filter_upwards [d] with s hs
    exact fun a ha v hv => hs (fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩) v hv
  have bd : ∀ᶠ s in 𝓝 t,TableBound (k+2) L (D s) := by
    filter_upwards [bnd] with s hs
    intro a ha v hv
    let i : J := fun i => ⟨a i,Nat.lt_succ_of_le (ha i)⟩
    exact (hs i v hv).trans (by exact_mod_cast hL (mem_range_self i))
  have coher : ∀ᶠ s in 𝓝 t,Coherent (k+2) (T s) := hb.mono (fun _ h => (bounded_mono h (by omega)).1)
  have final := Transfer14.horizontal_local coher apply' bd
  refine ⟨L,final.mono (fun s h => bounded_of_exact h.1 h.2 ?_)⟩
  intro v hv;change xder (row (f x) 0) s v = delta 0 (f x) (Local.put s v);rw [row_zero];rfl
end EAC.ResultI.Count.HP.Uniform.FibreJoint14
end
