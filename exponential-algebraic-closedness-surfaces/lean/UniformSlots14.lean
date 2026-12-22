module
public import UniformGuards14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Tame14
open Kit14 Geo Trace14 ManyCapture14 Capture14 SurfaceCount VectorPivot14
variable {I J : Type} {p n K : ℕ} {flag : Bool}
theorem slice_image_rel {F : (Option I→ℝ)→Set (Space 2)} (hF : Format b F)
    {f : VectorPivot14.Map (Option I) n} (hf : Encoded b f) : VectorRel b (Kit14.sliceImage F f) := by
  intro α U x t z hx ht hz
  have hp : V b U (fun a => Exact14.field (x a) (t a)) := by
    rintro (_|i)
    · exact ht
    exact hx i
  apply (exV (fun (a : α) (v : Space 2) => v∈F (Exact14.field (x a) (t a)) ∧
    ∀j, f (Exact14.field (x a) (t a)) v j=z a j) ?_).congr
  · intro a; constructor
    · rintro ⟨v,h,e⟩;exact ⟨v,h,funext e⟩
    rintro ⟨v,h,e⟩;exact ⟨v,h,congrFun e⟩
  refine (evalFormat hF (fun i=>old (hp i) 2) (freshV b U 2)).conj ?_
  exact Form.all _ (fun j=>hf j (fun i=>old (hp i) 2) (freshV b U 2) (old (hz j) 2))

theorem selected_planar [Fintype I] [NeZero n] (un : Tameness b)
    {F : (Option I→ℝ)→Set (Space 2)} (hF : Format b F)
    {f : VectorPivot14.Map (Option I) n} (hf : Encoded b f) (m r : ℕ) :
    ∃ (K B N : ℕ) (D : Fin N→Bank b 2 n) (c : (I→ℝ)→ℝ→Kit14.Slots D K→ℝ),
    (∀i, MapR b (fun x t => c x t i)) ∧ ∀x t, Valid F f (Exact14.field x t) →
      Kit14.Covers D K (Kit14.sliceImage F f) (fun j => Admissible (D j) m r B (Kit14.sliceImage F f)) x t (c x t) := by
  let k := max m r + 1
  obtain ⟨M,hM,K,B,H⟩ := planar_named un hF hf (r:=k) (by dsimp [k]; omega)
  obtain ⟨N,D,c,hc,Q⟩ := select_guards un m r k K B (by dsimp [k];omega) (by dsimp [k];omega)
    (slice_image_rel hF hf) hM
  exact ⟨K,B,N,D,c,hc,fun x t h=> Q x t (H _ h)⟩


end EAC.ResultI.Count.HP.Uniform.Tame14
end
