module
public import VectorException14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo Capture14 Trace14 SurfaceCount SurfaceSigns
variable {I J α : Type} {flag : Bool} {U : Set (α → ℂ)}

def finest (f : J → (I → ℝ) → Space (p+1) → ℝ) (j : J) (x : I → ℝ) (t : ℝ) (y : Space p) :=
  unit t ∧ cube y ∧ ∀ k v, cube v → (xder (f k x) t v)^2 ≤ 1 + (xder (f j x) t y)^2

theorem all_vec (P : α → Space p → Prop)
    (h : Form flag (extra U p) (fun z => P z.1 (Local.readV z.2))) :
    Form flag U (fun a => ∀ v, P a v) :=
  (exV (fun a v => ¬ P a v) h.neg).neg.congr (fun _ => not_exists_not)

theorem finest_rel [Fintype J] {f : J → (I → ℝ) → Space (p+1) → ℝ} (hf : ∀j, SliceGraph flag (f j)) (j : J) :
    VectorRel flag (finest f j) := by
  intro α U x t y hx ht hy
  refine (unit_form ht).conj ((cube_formula hy).conj (Form.all _ fun k => ?_))
  apply all_vec
  refine imp (cube_formula (freshV flag U p)) ?_
  apply plug_der (hf k) (fun i => old (hx i) p) (old ht p) (freshV flag U p)
    (fun a v => v^2 ≤ 1+(xder (f j (x a.1)) (t a.1) (y a.1))^2)
  apply plug_der (hf j) (fun i => w (old (hx i) p)) (w (old ht p)) (fun i => w (old (hy i) p))
    (fun a v => (Local.readV a.2 0)^2 ≤ 1+v^2)
  apply (lt _ (sq_term (w (fresh flag _)))).neg.congr (fun _ => not_lt)
  simpa only [T,Complex.ofReal_add] using (c (b:=flag) (U:=_) 1).add (sq_term (fresh flag _))

theorem finest_exists [Fintype J] [Nonempty J] (f : J → (I → ℝ) → Space (p+1) → ℝ) {x t} (ht : unit t)
    (hs : ∀ k, BddAbove (values (f k x) t)) : ∃ j y, finest f j x t y := by
  classical
  let S := ⋃ j, values (f j x) t
  choose u hu using hs
  obtain ⟨C,hC⟩ := Finite.bddAbove_range u
  have hS : BddAbove S := ⟨C,fun z hz => by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact (hu j hj).trans (hC (mem_range_self j))⟩
  have half : cube (fun _ : Fin p => (1/2 : ℝ)) := by intro _; constructor <;> norm_num
  have nS : S.Nonempty := ⟨_,mem_iUnion.mpr ⟨Classical.arbitrary J,_,half,rfl⟩⟩
  obtain ⟨_,hm,he⟩ := exists_lt_of_lt_csSup nS (show sSup S-1 < sSup S by linarith)
  obtain ⟨j,y,hy,rfl⟩ := mem_iUnion.mp hm
  refine ⟨j,y,ht,hy,fun k v hv => ?_⟩
  have b := le_csSup hS (show xder (f k x) t v ^ 2 ∈ S from mem_iUnion.mpr ⟨k,v,hv,rfl⟩)
  linarith

theorem bank_finest [Fintype I] [Fintype J] (un : Scalar flag) (Good : (I → ℝ) → Prop)
    {f : J → (I → ℝ) → Space (p+1) → ℝ} (hf : ∀j, SliceGraph flag (f j)) (M : ℕ)
    (hb : ∀ j x, Good x → ∀ t v, unit t → cube v → |f j x (Local.put t v)| ≤ 1)
    (hd : ∀ j x, Good x → ∀ z, cube z → DifferentiableAt ℝ (f j x) z)
    (hy : ∀ j x, Good x → ∀ z, cube z → ∀ l : Fin p, |delta l.succ (f j x) z| ≤ M)
    {r : ℕ} (hr : 0<r) (j : J) :
    ∃ W : Set (Space 1 → Space 1), Catalogue flag W ∧ (∀ c, scalarClock (fun _ => c) ∈ W) ∧
      ∃ K B : ℕ, ∀ x, Good x → ∃ D : Fin K → Sheet r B (p+2), ∀ t, unit t →
        (∃ y, finest f j x t y) → ∃ i a, unit a ∧ trace (D i) a 0=t ∧
        scalarClock (fun s => trace (D i) s 0)∈W ∧ ∀s,unit s → unit (trace (D i) s 0) ∧
        ∀ k v, cube v → |speed (D i) s 0 * xder (f k x) (trace (D i) s 0) v| ≤ B*(2+p*(M:ℝ)) := by
  obtain ⟨W,hW,cw,K,B,H⟩ := marked un Good (finest_rel hf j) (hf j)
    (fun x good t v hp => ⟨abs_le.mpr ⟨by linarith [hp.1.1],hp.1.2.le⟩,
    cube_box hp.2.1,hb j x good _ _ hp.1 hp.2.1⟩) r
  refine ⟨W,hW,cw,K,B,fun x gx => ?_⟩
  obtain ⟨D,hD⟩ := H x gx
  refine ⟨D,fun t ht ex => ?_⟩
  obtain ⟨i,a,ha,ea,mem,hi⟩ := hD t ⟨ht.1.le,ht.2.le⟩ ex
  refine ⟨i,a,ha,ea,mem,fun s hs => ?_⟩
  have hp := (hi s hs).1
  have hcube : cube (trace (D i) s) := by
    intro z;cases z using Fin.cases with
    | zero => exact hp.1
    | succ z => exact hp.2.1 z
  refine ⟨hp.1,fun k v hv => ?_⟩
  apply transfer (D i) hr (f j x) hs (hd j x gx _ hcube) (fun z hz => (hi z hz).2) (hy j x gx _ hcube)
  have H := hp.2.2 k v hv
  simpa only [xder,put_tail] using H

end EAC.ResultI.Count.HP.Uniform.ManyCapture14
