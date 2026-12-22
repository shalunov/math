module
public import FibreSlots14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Kit14
open Geo Trace14 ManyCapture14 Capture14 SurfaceCount VectorPivot14
variable {I J : Type} {p n K : ℕ} {flag : Bool}
def sliceImage (F : (Option I→ℝ)→Set (Space 2)) (f : VectorPivot14.Map (Option I) n)
    (x : I→ℝ) (t : ℝ) (z : Space n) := z ∈ f (Exact14.field x t) '' F (Exact14.field x t)
theorem slice_image_rel {F : (Option I→ℝ)→Set (Space 2)} (hF : Format true F)
    {f : VectorPivot14.Map (Option I) n} (hf : Enc f) : VectorRel true (sliceImage F f) := by
  intro α U x t z hx ht hz
  have hp : V true U (fun a => Exact14.field (x a) (t a)) := by
    rintro (_|i)
    · exact ht
    exact hx i
  apply (exV (fun (a : α) (v : Space 2) => v∈F (Exact14.field (x a) (t a)) ∧
    ∀j, f (Exact14.field (x a) (t a)) v j=z a j) ?_).congr
  · intro a; constructor
    · rintro ⟨v,h,e⟩;exact ⟨v,h,funext e⟩
    rintro ⟨v,h,e⟩;exact ⟨v,h,congrFun e⟩
  refine (evalFormat hF (fun i=>old (hp i) 2) (freshV true U 2)).conj ?_
  exact Form.all _ (fun j=>hf j (fun i=>old (hp i) 2) (freshV true U 2) (old (hz j) 2))

theorem selected_planar [Fintype I] [NeZero n] (un : Local.Unary)
    {F : (Option I→ℝ)→Set (Space 2)} (hF : Format true F)
    {f : VectorPivot14.Map (Option I) n} (hf : Enc f) (m r : ℕ) :
    ∃ (K B N : ℕ) (D : Fin N→Bank true 2 n) (c : (I→ℝ)→ℝ→Slots D K→ℝ),
    (∀i, MapR true (fun x t => c x t i)) ∧ ∀x t, Valid F f (Exact14.field x t) →
      Covers D K (sliceImage F f) (fun j => Admissible (D j) m r B (sliceImage F f)) x t (c x t) := by
  let k := max m r + 1
  obtain ⟨M,hM,K,B,H⟩ := planar_named un hF hf (r:=k) (by dsimp [k]; omega)
  obtain ⟨N,D,c,hc,Q⟩ := select_guards un m r k K B (by dsimp [k];omega) (by dsimp [k];omega)
    (slice_image_rel hF hf) hM
  exact ⟨K,B,N,D,c,hc,fun x t h=> Q x t (H _ h)⟩

theorem plug_slots {S α : Type} [Fintype S] {c : (I→ℝ)→ℝ→S→ℝ}
    (hc : ∀i,MapR flag (fun x t => c x t i)) {U : Set (α→ℂ)} {x : α→I→ℝ} {t : α→ℝ}
    (hx : V flag U x) (ht : T flag U t) (P : α→(S→ℝ)→Prop)
    (hp : Form flag (extra U (Fintype.card S)) (fun a => P a.1 (Local.readV a.2 ∘ (Fintype.equivFin S)))) :
    Form flag U (fun a => P a (c (x a) (t a))) := by
  classical
  let e := Fintype.equivFin S
  let f := fun x t (i : Fin (Fintype.card S)) => c x t (e.symm i)
  have hf : Curve flag f := fun i => hc (e.symm i)
  apply (Ruled.plug_curve hf hx ht (fun a v => P a (v ∘ e)) ?_).congr
  · intro a
    have he : f (x a) (t a) ∘ e = c (x a) (t a) := by funext j;simp [f]
    rw [he]
  exact hp
end EAC.ResultI.Count.HP.Uniform.Kit14
