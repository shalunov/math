module
public import RowSamples14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open Pair14 EAC.ResultI.Count.HP.Uniform.SurfaceSigns
variable {S I J H:Type} [Fintype I] [Fintype J] [Fintype H]
def planar (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (j:J) (z:ℝ×ℝ) := val e a b q j ![z.1,z.2]
theorem planar_cont (e:J→Bool) (a b:J→ParamPoly I 2) (q:I→ℝ) (j:J) : Continuous (planar e a b q j) :=
  (residual_smooth (e j) (specialise q (a j)) (specialise q (b j))).continuous.comp
    ((Homeomorph.finTwoArrow (X:=ℝ)).symm.continuous)
def repeatBank {Y:Type} (l:J→Y) (r:H→Y) : Copies H J→Y := Sum.elim l (fun t=>r t.2)
theorem sign_pos (d:Bool) (x:ℝ) : 0<orient d x ↔ sgn3 x = (if d then 2 else 0) := by
  cases d <;> simp only [orient,sgn3,Bool.false_eq_true,ite_false,ite_true] <;> split_ifs <;> norm_num <;> grind

theorem pick_sign (s:Fin 3) (h:s≠1) : (if decide (s=2) then (2:Fin 3) else 0)=s := by fin_cases s <;> simp_all

/-- Exact unbounded nonlinear witness over any conjunction of genuine
independently coupled exponential/arctangent polynomial residuals.
Both equalities and strict inequalities may occur, without any regularity
or rank assumption on the joint zero set. -/
theorem exact_hard (e:J→Bool) (a b:J→ParamPoly I 2) (f:H→Bool) (c g:H→ParamPoly I 2) (d:J→Bool) :
    BoundaryFinite (fun z:(I→ℝ)×ℝ=>z.2∈hard (fun j w=>orient (d j) (planar e a b z.1 j w)) (planar f c g z.1)) := by
  let E:=repeatBank e f;let A:=repeatBank a c;let B:=repeatBank b g
  let Q: (Copies H J→Fin 3)→Prop := fun signs=>∀j,signs j=(if positive d j then 2 else 0)
  obtain ⟨K,C⟩:=generic_frontier E A B
  apply boundary_from_size (K:=K)
  intro q;apply sampled_frontier;intro T
  let G:=planar e a b q;let U:=planar f c g q
  obtain ⟨R,hR,v₀,near⟩:=prepared_sample G U (planar_cont e a b q) (planar_cont f c g q) d T
  obtain ⟨L₀,bd⟩:=(T.finite_toSet.image (fun y:ℝ=>|y|)).bddAbove
  let L:=max 1 L₀
  have pos : 0≤L := zero_le_one.trans (le_max_left ..)
  have within {x:ℝ} (h:x∈T) : x∈Icc (-L) L := abs_le.mp ((bd ⟨x,h,rfl⟩).trans (le_max_right ..))
  obtain ⟨V,ov,dense,bound⟩:=C q L R pos
  obtain ⟨v,hv,ok⟩:=((mem_closure_iff_frequently.mp (dense v₀)).and_eventually near).exists
  refine ⟨clippedQuery E A B q v L R Q,bound v hv Q,fun t ht=>?_⟩
  have eq (w:ℝ) : strictRows (mergeF G U) (positive d) v (t,w) ↔ Q (Signs (shifted E A B q v) (t,w)) := by
    apply forall_congr';rintro (j|⟨p,i⟩)
    · exact sign_pos _ _
    exact sign_pos _ _
  change t∈hard (fun j z=>orient (d j) (G j z)) U ↔ t∈Icc (-L) L ∧ ∃w∈Icc (-R) R,Q (Signs (shifted E A B q v) (t,w))
  rw [show t∈hard (fun j z=>orient (d j) (G j z)) U ↔ _ from ok t ht]
  exact (exists_congr (fun w=>and_congr_right (fun _=>eq w))).trans (and_iff_right (within ht)).symm

def unbounded (e:J→Bool) (a b:J→ParamPoly I 2) (Q:(J→Fin 3)→Prop) (q:I→ℝ) :=
  {x|∃t:ℝ,Q (Signs (planar e a b q) (x,t))}
theorem fixed_sign (e:J→Bool) (a b:J→ParamPoly I 2) (s:J→Fin 3) :
    BoundaryFinite (fun z:(I→ℝ)×ℝ=>∃t:ℝ,Signs (planar e a b z.1) (z.2,t)=s) := by
  classical
  let N:={j:J//s j≠1};let Z:={j:J//s j=1}
  let d:N→Bool:=fun j=>decide (s j.val=2)
  have H:=exact_hard (fun j:N=>e j) (fun j:N=>a j) (fun j:N=>b j) (fun j:Z=>e j) (fun j:Z=>a j) (fun j:Z=>b j) d
  have eq (q:I→ℝ) x t : Signs (planar e a b q) (x,t)=s ↔
    (∀j:N,0<orient (d j) (planar e a b q j (x,t))) ∧ ∀j:Z,planar e a b q j (x,t)=0 := by
    constructor
    · intro ht;constructor
      · intro j;apply (sign_pos _ _).mpr;rw [show sgn3 (planar e a b q j (x,t))=s j from congrFun ht j]
        exact (pick_sign _ j.property).symm
      intro j;have hh:=congrFun ht j;change sgn3 (planar e a b q j (x,t))=s j at hh
      rw [j.property] at hh;unfold sgn3 at hh;split_ifs at hh <;> first | rfl | assumption | contradiction | omega
    rintro ⟨pos,zer⟩;funext j
    by_cases h:s j=1
    · have z:=zer (⟨j,h⟩:Z);change sgn3 (planar e a b q j (x,t))=s j;rw [h,z];simp [sgn3]
    have hh:=(sign_pos _ _).mp (pos (⟨j,h⟩:N))
    change sgn3 (planar e a b q j (x,t))=s j
    exact hh.trans (pick_sign _ h)
  have endEq (z:(I→ℝ)×ℝ) : (∃t:ℝ,Signs (planar e a b z.1) (z.2,t)=s) ↔ z.2∈hard
      (fun (j:N) w=>orient (d j) (planar (fun j:N=>e j) (fun j:N=>a j) (fun j:N=>b j) z.1 j w))
      (planar (fun j:Z=>e j) (fun j:Z=>a j) (fun j:Z=>b j) z.1) := exists_congr fun t=>eq z.1 z.2 t
  simpa only [endEq] using H
/-- Uniformly finite scalar frontier for ANY Boolean sign prescription,
with one real quantified witness interacting with the output in each
of arbitrarily many polynomial arguments of exp and atan. -/
theorem interacting_projection (e:J→Bool) (a b:J→ParamPoly I 2) (Q:(J→Fin 3)→Prop) :
    BoundaryFinite (fun z:(I→ℝ)×ℝ=>z.2∈unbounded e a b Q z.1) := by
  classical
  let P (s:J→Fin 3):=fun z:(I→ℝ)×ℝ=>∃t:ℝ,Signs (planar e a b z.1) (z.2,t)=s
  have h:=finite_boolean_boundaries (P:=P) (fixed_sign e a b) (fun f=>∃s,Q s ∧ f s)
  have eq (z:(I→ℝ)×ℝ) : (∃s,Q s ∧ P s z) ↔ z.2∈unbounded e a b Q z.1 := by
    constructor
    · rintro ⟨s,hs,t,ht⟩;exact ⟨t,ht.symm ▸ hs⟩
    rintro ⟨t,ht⟩;exact ⟨_,ht,t,rfl⟩
  simpa only [eq] using h
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
