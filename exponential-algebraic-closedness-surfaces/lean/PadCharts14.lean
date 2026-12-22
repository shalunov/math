module
public import MinorSectors14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Uniform.Minor14
open Geo Generic14 Product14

theorem pad_jet {p r B : ℕ} {f : Space p → ℝ} (h : JetBound r B f) :
    JetBound r B (fun v : Space (p+1) => f (Fin.tail v)) := by
  obtain ⟨bound,D,hd,he,hb⟩ := h
  let E : Data (p+1) := fun a v => if a 0 = 0 then D (Fin.tail a) (Fin.tail v) else 0
  have bz (a : HP.Index (p+1)) : bump a 0 0 ≠ 0 := by simp [bump]
  have bs (a : HP.Index (p+1)) (i : Fin p) : bump a i.succ 0 = a 0 := by simp [bump,Ne.symm (Fin.succ_ne_zero i)]
  have bt (a : HP.Index (p+1)) (i : Fin p) : Fin.tail (bump a i.succ) = bump (Fin.tail a) i := by
    funext k;simp [bump,Fin.tail]
  refine ⟨fun v hv => bound _ (fun i => hv i.succ),E,?_,?_,?_⟩
  · intro a ha x y hx hy t ht
    by_cases hz : a 0=0
    · have H := hd (Fin.tail a) (fun i => ha i.succ) (Fin.tail x) (Fin.tail y)
        (fun i => hx i.succ) (fun i => hy i.succ) t ht
      simp only [E,hz,ite_true,Fin.sum_univ_succ,bz,ite_false,mul_zero,zero_add,bs,bt] 
      exact H
    have H := hasDerivAt_const t (0:ℝ)
    simpa only [E,hz,ite_false,Fin.sum_univ_succ,bz,bs,mul_zero,Finset.sum_const_zero,add_zero] using H
  · funext v
    change D 0 (Fin.tail v) = _
    rw [he]
  intro a ha v hv
  by_cases hz : a 0=0
  · simpa [E,hz] using hb (Fin.tail a) (fun i => ha i.succ) (Fin.tail v) (fun i => hv i.succ)
  simp [E,hz]

theorem pad_cover {p r K B n : ℕ} {S : Set (Space n)} (h : cover p r K B S) : cover (p+1) r K B S := by
  obtain ⟨g,hg,H⟩ := h
  refine ⟨fun i v => g i (Fin.tail v),fun i j => pad_jet (hg i j),?_⟩
  intro z hz
  obtain ⟨i,v,hv,he⟩ := H z hz
  refine ⟨i,Local.put (1/2) v,?_,he⟩
  intro j;cases j using Fin.cases with
  | zero => change 0 < (1:ℝ)/2 ∧ (1:ℝ)/2 < 1;norm_num
  | succ j => exact hv j
end EAC.ResultI.Count.HP.Uniform.Minor14
end
