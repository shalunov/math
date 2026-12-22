module
public import PfaffSemiCurve14
public import ImageTwo14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open EAC.ResultI.Count.HP.Uniform Uniform.Generic14 Uniform.SurfaceCount Uniform.Capture14
open Geo Uniform.Tame14
variable {I J : Type} {n : ℕ}
def clock1 (s : ℝ) : Space 1 := fun _=>4*s-2
theorem clock1_form {α : Type} {U : Set (α→ℂ)} {s : α→ℝ} (hs : T b U s) :
    V b U (fun a => clock1 (s a)) :=
  fun _=>Uniform.sub (Ruled.mul_term (Uniform.c 4) hs) (Uniform.c 2)
theorem clock1_onto {v : Space 1} (h : inBox v) : ∃t,unit t ∧ clock1 t=v := by
  obtain ⟨l,r⟩ := abs_le.mp (h 0)
  refine ⟨(v 0+2)/4,⟨by linarith,by linarith⟩,?_⟩
  funext j;fin_cases j;dsimp [clock1];ring
def sect {n :ℕ} (E : J→Bool) (X Y : J→(I→ℝ)→Space n→ℝ)
    (g : (I→ℝ)→Space n→ℝ) (D : (I→ℝ)→Set (Space n)) x :=
  {z | ∃v∈D x,inBox v ∧ (∀j,Y j x v=value (E j) (X j x v)) ∧ g x v=z}

/-- Unconditional uniform finiteness of a thin projection after intersecting any fixed
semialgebraic one-dimensional witness fibre in any ambient dimension with any
finite number of primitive exp/arctan graph constraints. Primitive arguments
and the projection can be arbitrary semialgebraic functions; no rank or
smoothness/transversality of the carrier, graph or projection is required. -/
theorem bounded_intrinsic [Fintype I] [Fintype J] (E : J→Bool)
    {X Y : J→(I→ℝ)→Space n→ℝ} (hx : ∀j,SliceGraph false (X j)) (hy : ∀j,SliceGraph false (Y j))
    {g : (I→ℝ)→Space n→ℝ} (hg : SliceGraph false g)
    {D : (I→ℝ)→Set (Space n)} (hD : Format false D) :
    ∃K,∀x,DimLE 1 (D x) → interior (sect E X Y g D x)=∅ → Size (·∈sect E X Y g D x) K := by
  classical
  obtain ⟨L,f,hf,hA,cov⟩ := intrinsic_exact scalar_false (by intro ee;cases ee) hD (p:=1) (by decide)
  let walk (i : Fin L) x t := f i x (clock1 t)
  let act (i : Fin L) x t := clock1 t ∈ activeImage D (f i) x
  have af (i) : Uniform.Test false (act i) := fun x t => evalFormat (hA i) x (clock1_form t)
  have wf (i) {v : (I→ℝ)→Space n→ℝ} (h : SliceGraph false v) : MapR false (fun x t=>v x (walk i x t)) :=
    fun x t z => comp_graph (hf i) h x (clock1_form t) z
  let A i x := {z | ∃t,unit t ∧ act i x t ∧ (∀j,Y j x (walk i x t)=value (E j) (X j x (walk i x t))) ∧ g x (walk i x t)=z}
  have h (i : Fin L) : ∃K,∀x,interior (A i x)=∅ → Size (·∈A i x) K :=
    intrinsic_leaves scalar_false E (fun j=>wf i (hx j)) (fun j=>wf i (hy j)) (wf i hg) (af i)
  choose k hk using h
  obtain ⟨K,hK⟩ := Finite.bddAbove_range k
  refine ⟨Fintype.card (Fin L)*K,fun x dim he=>?_⟩
  have sub (i) : A i x ⊆ sect E X Y g D x := by
    rintro z ⟨t,_,a,hj,rfl⟩
    exact ⟨walk i x t,a.2.2,a.2.1,hj,rfl⟩
  apply Size.cover (fun i z=>z∈A i x)
  · rintro z ⟨v,hv,box,H,rfl⟩
    obtain ⟨i,w,ha,eq⟩ := mem_iUnion.mp ((cov x dim) ▸ (show v∈{v∈D x|inBox v} from ⟨hv,box⟩))
    obtain ⟨t,ht,et⟩ := clock1_onto ha.1
    have ev : walk i x t=v := by simpa only [walk,et] using eq
    exact ⟨i,t,ht,by simpa only [act,et] using ha,ev.symm ▸ H,congrArg (g x) ev⟩
  intro i
  apply (hk i x ?_).mono (hK (mem_range_self i))
  exact subset_empty_iff.mp (he ▸ interior_mono (sub i))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
end
