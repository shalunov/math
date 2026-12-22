module
public import VectorSample14
public import ParamClocks14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.ManyCapture14
open Geo SurfaceCount Capture14 Trace14

def stamp (g : (I → ℝ) → ℝ → Space p) (f : (I → ℝ) → Space (p+1) → ℝ)
    (x : I → ℝ) (t : ℝ) : Space (p+2) :=
  Fin.snoc (Local.put t (g x t)) (f x (Local.put t (g x t)))

theorem stamp_form {g : (I → ℝ) → ℝ → Space p} {f : (I → ℝ) → Space (p+1) → ℝ}
    (hg : Curve flag g) (hf : SliceGraph flag f) : Curve flag (stamp g f) := by
  intro j
  cases j using Fin.lastCases with
  | last =>
    intro α U x t y hx ht hy
    simp only [stamp,Fin.snoc_last]
    apply Ruled.plug_curve hg hx ht (fun a v => f (x a) (Local.put (t a) v) = y a)
    exact hf (fun j => old (hx j) p) (putTerms (old ht p) (freshV flag U p)) (old hy p)
  | cast c =>
    cases c using Fin.cases with
    | zero =>
      intro α U x t y hx ht hy
      simpa only [stamp,Fin.snoc_castSucc,Local.put,Fin.cons_zero] using eq ht hy
    | succ i =>
      intro α U x t y hx ht hy
      simpa only [stamp,Fin.snoc_castSucc,Local.put,Fin.cons_succ] using hg i hx ht hy

theorem active_form {g : (I → ℝ) → ℝ → Space p} {R : (I → ℝ) → ℝ → Space p → Prop}
    (hg : Curve flag g) (hR : VectorRel flag R) : Test flag (fun x t => R x t (g x t)) := by
  intro α U x t hx ht
  exact Ruled.plug_curve hg hx ht (fun a v => R (x a) (t a) v)
    (hR (fun j => old (hx j) p) (old ht p) (freshV flag U p))

/-- One uniformly charted true marked curve through each nonempty vector
relation fibre, all its points remaining in the chosen relation; all real
parameters are chosen after the clock formula, cardinality, and slope bound. -/
theorem marked [Fintype I] (un : Scalar flag) (Good : (I → ℝ) → Prop)
    {R : (I → ℝ) → ℝ → Space p → Prop} {f : (I → ℝ) → Space (p+1) → ℝ}
    (hR : VectorRel flag R) (hf : SliceGraph flag f)
    (hbox : ∀ x, Good x → ∀ t v, R x t v → |t| ≤ 1 ∧ inBox v ∧ |f x (Local.put t v)| ≤ 1) (r : ℕ) :
    ∃ W : Set (Space 1 → Space 1), Catalogue flag W ∧ (∀ c, scalarClock (fun _ => c) ∈ W) ∧
      ∃ K B : ℕ, ∀ x, Good x → ∃ Q : Fin K → Sheet r B (p+2),
      ∀ t ∈ Icc (0:ℝ) 1, (∃ v, R x t v) → ∃ i a, unit a ∧ trace (Q i) a 0 = t ∧
        scalarClock (fun s => trace (Q i) s 0) ∈ W ∧ ∀ s, unit s →
        R x (trace (Q i) s 0) (Fin.tail (trace (Q i) s)) ∧ f x (trace (Q i) s) = mark (Q i) s := by
  obtain ⟨g,hg,sel⟩ := sample_vector un p hR
  let G := stamp g f
  have hG := stamp_form hg hf
  let P := fun x t => R x t (g x t)
  obtain ⟨K,H⟩ := Trace14.uniform_curves (f:=G) (P:=P) un hG (active_form hg hR) r
  let j0 := (0 : Fin (p+1)).castSucc
  refine ⟨clockFamily (walk G) j0,clock_catalogue (walk_form (f:=G) hG) j0,
    fun c => Or.inl ⟨c,rfl⟩,K,EAC.ResultI.Count.HP.Uniform.speed (p+2),?_⟩
  intro x gx
  obtain ⟨Q,HQ⟩ := H x (fun t ht j => by
    obtain ⟨h0,hv,hz⟩ := hbox x gx t _ ht
    cases j using Fin.lastCases with
    | last => simpa [G,stamp] using hz
    | cast a =>
      cases a using Fin.cases with
      | zero => simpa [G,stamp,Local.put] using h0
      | succ i =>
        change |stamp g f x t i.succ.castSucc| ≤ 1
        unfold stamp
        rw [Fin.snoc_castSucc]; exact hv i)
  refine ⟨Q,?_⟩
  rintro t ht ⟨v,hv⟩
  have hp : P x t := (sel x t ⟨v,(hbox x gx t v hv).2.1,hv⟩).2
  obtain ⟨i,a,ha,he,hi,recipe⟩ := HQ (G x t) ⟨t,ht,hp,rfl⟩
  refine ⟨i,a,ha,?_,recipe_clock recipe j0,?_⟩
  · simpa [trace,j0,G,stamp,Local.put] using he j0
  intro s hs
  obtain ⟨w,_,hw,ew⟩ := hi s hs
  have ht' : trace (Q i) s = Local.put w (g x w) := by
    funext j
    exact (congrFun ew j.castSucc).symm.trans (by simp [G,stamp])
  have hm : mark (Q i) s = f x (Local.put w (g x w)) :=
    (congrFun ew (Fin.last (p+1))).symm.trans (by simp [G,stamp])
  rw [ht',hm]
  exact ⟨hw,rfl⟩

end EAC.ResultI.Count.HP.Uniform.ManyCapture14
