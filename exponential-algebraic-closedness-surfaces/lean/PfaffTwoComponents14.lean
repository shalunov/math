module
public import PfaffCompactComponents14
@[expose] public section
noncomputable section
open Set Filter Topology Metric MvPolynomial
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
variable {I J : Type} {d:ℕ}
theorem closed_zeros (e f:Bool) (a b:ParamPoly I d) (P:J→ParamPoly I (d+2)) (q:I→ℝ) :
    IsClosed (zeros e f a b P q) := by
  rw [show zeros e f a b P q=⋂j,{x|energy e f (specialise q a) (specialise q b) (specialise q (P j)) x=0} by
    ext x;simp [zeros]]
  exact isClosed_iInter fun j=>isClosed_eq (energy_sm _ _ _ _ _ 1).continuous continuous_const
theorem tail_cont : Continuous (Fin.tail (n:=d) : Space (d+1)→Space d) :=
  continuous_pi fun i=>continuous_apply i.succ
theorem norm_cons (a:ℝ) (x:Space d) : norm2 (Fin.cons a x)=a^2+norm2 x := by simp [norm2,Fin.sum_univ_succ]
/-- Full spatial component bound for two independently evaluated primitives
over arbitrary real polynomial arguments, intersected with ANY finite algebraic
set in the lifted graph coordinates. No compactness, rank or dimension
restriction, nor a generic-position assumption. -/
theorem components [Fintype I] [Fintype J] (e f:Bool) (a b:ParamPoly I d) (P:J→ParamPoly I (d+2)) :
    ∃K,∀q, Size (component (zeros e f a b P q)) K ∧ PieceCover K (zeros e f a b P q) := by
  classical
  obtain ⟨K,cap⟩:=compact_components e f (liftA a) (liftA b) (clipped P)
  refine ⟨K,fun q=>?_⟩
  let Z:=zeros e f a b P q
  suffices h:Size (component Z) K from ⟨h,cover_of_components h⟩
  intro s hs
  choose x mem comp using fun j:s=>hs j.val j.prop
  obtain ⟨R,hr⟩:=Finite.bddAbove_range (fun j:s=>norm2 (x j))
  let W:=zeros e f (liftA a) (liftA b) (clipped P) (time q R)
  have eq : W={z:Space (d+1)|norm2 z=R ∧ Fin.tail z∈Z} := clip_eq .. 
  have cp:IsCompact W := (norm_compact R).of_isClosed_subset (closed_zeros ..) (fun z hz=>(eq ▸ hz).1)
  let V:=Fin.tail '' W
  have cv:PieceCover K V := pieces_image (cap _ cp) tail_cont.continuousOn
  have sub:V⊆Z := by rintro z ⟨w,hw,rfl⟩;exact (eq ▸ hw).2
  apply components_bound cv sub s
  intro C hc;let j:s:=⟨C,hc⟩
  refine ⟨x j,?_,comp j⟩
  let t:=Real.sqrt (R-norm2 (x j))
  have ht:t^2=R-norm2 (x j) := Real.sq_sqrt (sub_nonneg.mpr (hr (mem_range_self j)))
  refine ⟨Fin.cons t (x j),eq.symm ▸ ?_,rfl⟩
  exact ⟨by rw [norm_cons,ht];ring,mem j⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Lift14
end
