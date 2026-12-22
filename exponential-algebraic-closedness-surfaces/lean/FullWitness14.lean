module
public import ClippedProjection14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo Uniform.Capture14
variable {S I : Type} {n : ℕ}
/-- Local finiteness of the actual frontier on uniformly rescaled boxes
gives the SAME finite bound over the whole real line. -/
theorem unclip_boundary {P : S×ℝ→Prop}
    (h : BoundaryFinite (fun z : (S×ℝ)×ℝ=>|z.2|≤1 ∧ P (z.1.1,z.1.2*z.2))) :
    BoundaryFinite P := by
  classical
  obtain ⟨K,H⟩ := h;refine ⟨K,fun x=>?_⟩
  let bad := {t:ℝ|¬∀ᶠ y in 𝓝 t,P (x,y) ↔ P (x,t)}
  have bound : Size (fun t=>t∈bad) K := by
    intro s hs
    obtain ⟨A,hA⟩ := (s.finite_toSet.image (fun y:ℝ=>|y|)).bddAbove
    let D := max 1 (A+1)
    have pos : 0<D := zero_lt_one.trans_le (le_max_left ..)
    have cancel (y : ℝ) : D*(y/D)=y := by field_simp
    have inj : Function.Injective (fun y:ℝ=>y/D) := fun a c e=> (div_left_inj' pos.ne').mp e
    obtain ⟨T,hT,loc⟩ := H (x,D)
    have inc : s.image (fun t=>t/D)⊆T := by
      rintro _ hit
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hit
      by_contra miss
      have small : |t/D|<1 := by
        rw [abs_div,abs_of_pos pos,div_lt_one pos]
        exact ((hA ⟨t,ht,rfl⟩).trans_lt (lt_add_one A)).trans_le (le_max_right ..)
      have f : Continuous (fun y:ℝ=>y/D) := continuous_id.div_const _
      have a := (f.continuousAt (x:=t)).eventually (loc (t/D) miss)
      have c := ((continuous_abs.comp f).continuousAt (x:=t)).eventually_lt continuousAt_const small
      apply hs t ht
      filter_upwards [a,c] with y hy hy'
      change (|y/D|≤1 ∧ P (x,D*(y/D)) ↔ |t/D|≤1 ∧ P (x,D*(t/D))) at hy
      change |y/D|<1 at hy'
      simpa only [cancel,hy'.le,small.le,true_and] using hy
    have := (Finset.card_le_card inc).trans hT
    simpa only [Finset.card_image_of_injective _ inj] using this
  have fin : bad.Finite := by
    by_contra inf
    obtain ⟨s,hs,e⟩ := Set.Infinite.exists_subset_card_eq inf (K+1)
    have := bound s (fun t ht=>hs ht);omega
  refine ⟨fin.toFinset,bound _ (by simp),fun t ht=>?_⟩
  simpa [bad] using ht

def Circuit.reparam {X:Type} (q : X→S) : Circuit.Code S→Circuit.Code X
  | .var i=>.var (i.map (· ∘ q))
  | .bin o c d=>.bin o (c.reparam q) (d.reparam q)
  | .unary o c=>.unary o (c.reparam q)
theorem Circuit.reparam_run {X:Type} (q : X→S) (c : Circuit.Code S) (x t) :
    (c.reparam q).run x t=c.run (q x) t := by
  induction c with
  | var i=>cases i <;> rfl
  | bin o c d hc hd=>exact congrArg₂ o.apply hc hd
  | unary o c hc=>exact congrArg (value o) hc

/-- Full uniform one-dimensional cell decomposition for an unbounded
nonlinear witness controlling arbitrary scalar exp/atan circuits, with an
arbitrary further first-order semialgebraic relation. Thinness not assumed. -/
theorem circuit_witness_boundary (path : Fin n→Circuit.Code S) (q : S→I→ℝ)
    {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F) :
    BoundaryFinite (fun z:S×ℝ=>z.2∈shadow F (q z.1) (fun t j=>(path j).run z.1 t)) := by
  let P := S×ℝ
  let qp := fun (x:P)=>Exact14.field (q x.1) x.2
  let vp := fun (x:P) t j=>(path j).run x.1 t
  have hq (i) : (circuitRing P).test (fun z:P×ℝ=>qp z.1 i) := ⟨.var (some (fun x:P=>qp x i)),fun _ _=>rfl⟩
  have hv (j) : (circuitRing P).test (fun z:P×ℝ=>vp z.1 z.2 j) :=
    ⟨(path j).reparam Prod.fst,fun x t=>((path j).reparam_run Prod.fst x t).symm⟩
  exact unclip_boundary (witness_box_boundary (circuit_control P) hq hv (dilated_form hf))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
