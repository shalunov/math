module
public import PivotSigns14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open EAC.ResultI.Count.HP.Uniform.SurfaceSigns
variable {J:Type} [Fintype J]
/-- Explicit compact projection discriminant: witness escapes through
one of the two endpoints, two distinct atomic zero loci coincide, or the
unique zero fails the strict vertical inverse-function test. -/
def exceptional (F:J→ℝ×ℝ→ℝ) (a b:ℝ) := {x:ℝ|∃t∈Icc a b,∃j,F j (x,t)=0 ∧
  (t=a ∨ t=b ∨ (∃k,k≠j ∧ F k (x,t)=0) ∨ ¬VerticalRegular (F j) x t)}

theorem frontier_feasible {F:J→ℝ×ℝ→ℝ} (hF:∀j,Continuous (F j)) (a b:ℝ) (q:J→Fin 3) :
    frontier (feasible F a b q) ⊆ exceptional F a b := by
  classical
  let C := Icc a b
  let W := {z:ℝ×↥C|Signs F (z.1,z.2.val)=q}
  have eq : Prod.fst '' W=feasible F a b q := by
    ext x;constructor
    · rintro ⟨⟨x,t⟩,ht,rfl⟩;exact ⟨t.val,t.property,ht⟩
    rintro ⟨t,ht,hq⟩;exact ⟨(x,⟨t,ht⟩),hq,rfl⟩
  letI : CompactSpace ↥C := isCompact_iff_compactSpace.mp isCompact_Icc
  intro x hx
  have hz : x∈closure (Prod.fst '' W) := eq.symm ▸ hx.1
  obtain ⟨⟨x,t⟩,limit,rfl⟩ := isClosedMap_fst_of_compactSpace.closure_image_subset W hz
  have cl := mem_closure_iff_frequently.mp limit
  have preserved (k:J) (hn:F k (x,t.val)≠0) : sgn3 (F k (x,t.val))=q k := by
    let m := fun z : ℝ×↥C=>(z.1,z.2.val)
    have cm : Continuous m := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have near := (cm.continuousAt (x:=(x,t))).eventually (sign_const (hF k).continuousAt hn)
    obtain ⟨w,hw,e⟩:=(cl.and_eventually near).exists
    exact e.symm.trans (congrFun (show Signs F (m w)=q from hw) k)
  by_cases root : ∃j,F j (x,t.val)=0
  · obtain ⟨j,hj⟩:=root
    refine ⟨t,t.property,j,hj,?_⟩
    by_contra! no
    have inside : t.val∈Ioo a b := ⟨t.property.1.lt_of_ne no.1.symm,t.property.2.lt_of_ne no.2.1⟩
    apply hx.2 (pivot_tile hF j inside hj no.2.2.2 q ?_)
    intro k hk
    have ne := no.2.2.1 k hk
    exact ⟨ne,preserved k ne⟩
  push Not at root
  have near (k:J) : ∀ᶠ y in 𝓝 x, sgn3 (F k (y,t.val))=q k := by
    have h : Continuous (fun y:ℝ=>F k (y,t.val)) := (hF k).comp (continuous_id.prodMk continuous_const)
    exact (sign_const h.continuousAt (root k)).mono fun _ e=>e.trans (preserved k (root k))
  exfalso;apply hx.2;apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [eventually_all.mpr near] with z allK;exact ⟨t,t.property,funext allK⟩

def accepted (F:J→ℝ×ℝ→ℝ) (a b:ℝ) (Q:(J→Fin 3)→Prop) :=
  {x|∃t∈Icc a b,Q (Signs F (x,t))}
/-- Works for *any* Boolean rule on the complete finite sign vector,
all jointly continuous interacting level functions and all closed
intervals, including the degenerate and empty ones. -/
theorem frontier_accepted {F:J→ℝ×ℝ→ℝ} (hF:∀j,Continuous (F j)) (a b:ℝ) (Q:(J→Fin 3)→Prop) :
    frontier (accepted F a b Q) ⊆ exceptional F a b := by
  classical
  let R := {q|Q q}
  have e : accepted F a b Q=⋃q∈R,feasible F a b q := by
    ext x;constructor
    · rintro ⟨t,ht,ok⟩;exact mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨ok,t,ht,rfl⟩⟩
    rintro hz;obtain ⟨q,hq⟩:=mem_iUnion.mp hz;obtain ⟨r,t,ht,eq⟩:=mem_iUnion.mp hq
    exact ⟨t,ht,eq.symm ▸ r⟩
  rw [e];apply ((Set.toFinite R).frontier_biUnion_subset _).trans
  rintro x hx;obtain ⟨q,hq⟩:=mem_iUnion.mp hx;obtain ⟨_,h⟩:=mem_iUnion.mp hq
  exact frontier_feasible hF a b q h
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
