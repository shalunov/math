module
public import PulledSigns14
public import JetFaithful14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo
theorem double_slice_diff (g : Space 2 → Space 2) (j : Fin 2) {r B : ℕ} (hr : 0 < r)
    (h : JetBound r B (fun u => g (Uniform.Trace14.twiceArg u) j)) {a t : ℝ}
    (ha : a ∈ Ioo 0 2) (ht : t ∈ Ioo 0 2) :
    DifferentiableAt ℝ (fun y => g ![y,t] j) a := by
  obtain ⟨_,D,hd,he,_⟩ := h
  let x : Space 2 := ![a/4,t/2]
  let y : Space 2 := ![(a+2)/4,t/2]
  have hx : cube x := by intro i;fin_cases i <;> simp [x] <;> constructor <;> linarith [ha.1,ha.2,ht.1,ht.2]
  have hy : cube y := by intro i;fin_cases i <;> simp [y] <;> constructor <;> linarith [ha.1,ha.2,ht.1,ht.2]
  have hq := hd 0 (fun _ => hr) x y hx hy (a/2) (by constructor <;> linarith [ha.1,ha.2])
  rw [he] at hq
  let f := fun z : ℝ => z-a/2
  have hf : DifferentiableAt ℝ f a := differentiableAt_id.sub_const _
  have eq : f a = a/2 := by dsimp [f];ring
  rw [←eq] at hq
  have H := hq.differentiableAt.comp a hf
  have ex (s : ℝ) : Uniform.Trace14.twiceArg (mix x y (f s)) = ![s,t] := by
    ext i;fin_cases i <;> simp [Uniform.Trace14.twiceArg,mix,x,y,f] <;> ring
  simpa only [Function.comp_def,ex] using H
end EAC.ResultI.Count.HP.Geo
end
