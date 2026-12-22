module
public import RecipeSlots14
public import VectorBest14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Kit14
open Geo Trace14 ManyCapture14 Capture14 SurfaceCount
variable {I J : Type} {flag : Bool} {p n : ℕ}

/-- Allocate one vector of slots per candidate formula AND per possible chart
index. This avoids selecting a type-dependent discrete branch as x varies. -/
def Slots (D : J → Bank flag p n) (K : ℕ) := Σ (v : Fin K × J), (D v.2).Param
noncomputable instance [Fintype J] (D : J → Bank flag p n) (K : ℕ) : Fintype (Slots D K) := by
  let _ (j : J) := (D j).finite
  unfold Slots;infer_instance

def slot {D : J → Bank flag p n} {K : ℕ} (c : Slots D K → ℝ) (i : Fin K) (j : J) : (D j).Param → ℝ :=
  fun h => c ⟨(i,j),h⟩
def Covers (D : J → Bank flag p n) (K : ℕ) (Z : (I→ℝ) → ℝ → Space n → Prop)
    (A : ∀ j, (I→ℝ) → ℝ → ((D j).Param→ℝ) → Prop)
    (x : I→ℝ) (t : ℝ) (c : Slots D K → ℝ) :=
  ∀z, Z x t z → ∃ v : Fin K × J, A v.2 x t (slot c v.1 v.2) ∧
    ∃u,cube u ∧ (D v.2).eval (slot c v.1 v.2) u=z

theorem covers_form [Fintype J] (D : J → Bank flag p n) (K : ℕ) {Z : (I→ℝ) → ℝ → Space n → Prop}
    (hZ : VectorRel flag Z) {A : ∀j,(I→ℝ)→ℝ→((D j).Param→ℝ)→Prop} (hA : ∀j,SlotRel flag (A j)) :
    SlotRel flag (Covers D K Z A) := by
  intro α U x t c hx ht hc
  apply all_vec
  refine imp (hZ (fun i => old (hx i) n) (old ht n) (freshV flag U n)) ?_
  apply form_some
  intro v
  have hs : V flag (extra U n) (fun a => slot (c a.1) v.1 v.2) :=
    fun i => old (hc ⟨v,i⟩) n
  refine (hA v.2 (fun i => old (hx i) n) (old ht n) hs).conj ?_
  apply exV (fun (a : α × Point n) (u : Space p) => cube u ∧ (D v.2).eval (slot (c a.1) v.1 v.2) u = Local.readV a.2)
  refine (ManyCapture14.cube_formula (freshV flag _ p)).conj ?_
  apply (Form.all _ fun k => (D v.2).form k (x:=fun a => slot (c a.1.1) v.1 v.2)
    (fun j => old (hs j) p) (freshV flag _ p) (old (freshV flag U n k) p)).congr
  exact fun _ => funext_iff.symm

/-- Given K old chart maps with locally appropriate formulas, no additional
choice axiom for atlas parameters is needed: the entire replacement atlas
can be selected by fixed definable functions of the horizontal parameter.
Only chart slots that actually witness coverage must be admissible. -/
theorem select_atlas [Fintype I] [Fintype J] (un : Scalar flag) (D : J → Bank flag p n) (K : ℕ)
    {Z : (I→ℝ) → ℝ → Space n → Prop} (hZ : VectorRel flag Z)
    {A : ∀j,(I→ℝ)→ℝ→((D j).Param→ℝ)→Prop} (hA : ∀j,SlotRel flag (A j)) :
    ∃c : (I→ℝ) → ℝ → Slots D K → ℝ, (∀ i,MapR flag (fun x t => c x t i)) ∧
      ∀x t, (∃ G : Fin K → Space p → Space n, ∀ z, Z x t z →
        ∃ i j q,A j x t q ∧ (D j).eval q=G i ∧ ∃u,cube u ∧ G i u=z) →
        Covers D K Z A x t (c x t) := by
  classical
  obtain ⟨c,hc,hh⟩ := choose_slots un (covers_form D K hZ hA)
  refine ⟨c,hc,fun x t h => hh x t ?_⟩
  obtain ⟨G,H⟩ := h
  let use (i : Fin K) (j : J) := ∃q,A j x t q ∧ (D j).eval q=G i
  let q (i : Fin K) (j : J) : (D j).Param → ℝ := if h : use i j then h.choose else 0
  let c' : Slots D K → ℝ := fun s => q s.1.1 s.1.2 s.2
  refine ⟨c',?_⟩
  intro z hz
  obtain ⟨i,j,w,ha,ew,u,hu,eu⟩ := H z hz
  have huse : use i j := ⟨w,ha,ew⟩
  have HQ : A j x t (q i j) ∧ (D j).eval (q i j)=G i := by
    simpa [q,huse] using huse.choose_spec
  refine ⟨(i,j),HQ.1,u,hu,?_⟩
  exact (congrFun HQ.2 u).trans eu

end EAC.ResultI.Count.HP.Uniform.Kit14
