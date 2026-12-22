module
public import WeightedSheetTrace15
public import WeightedGlobalStrip15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped Classical ENNReal Function
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}
def frameBase (S:Set (Vec n)) (π:Vec n→Vec e):Set (Vec e):={u|Nonempty (FiberFrame S π u)}

theorem frameBase_open (S:Set (Vec n)) (π:Vec n→Vec e):IsOpen (frameBase S π):=by
  rw [isOpen_iff_mem_nhds];rintro u ⟨F⟩
  exact (eventually_eventually_nhds.mpr F.good).mono fun v hv=>⟨⟨F.J,F.g,hv⟩⟩

structure TraceBank (S:Set (Vec n)) (π:Vec n→Vec e) where
  Ω:ℕ→Set (Vec e)
  part:ℕ→Set (Vec e)
  J:ℕ→Finset ℂ
  g:∀i,↥(J i)→Vec e→Vec n
  opn:∀i,IsOpen (Ω i)
  measurable:∀i,MeasurableSet (part i)
  sub:∀i,part i⊆Ω i
  sep:Pairwise (Disjoint on part)
  cover:frameBase S π=⋃i,part i
  charts:∀i,∀v∈Ω i,(∀j,AnalyticAt ℂ (g i j) v) ∧ Function.Injective (fun j=>g i j v) ∧
    S∩π ⁻¹' {v}=range (fun j=>g i j v)

theorem partition_frame_base (S:Set (Vec n)) (π:Vec n→Vec e) (non:(frameBase S π).Nonempty):
    Nonempty (TraceBank S π):=by
  classical
  let F:=fun x:frameBase S π=>Classical.choice x.property
  let U (x:frameBase S π):=interior {v|(∀i,AnalyticAt ℂ ((F x).g i) v) ∧ Function.Injective (fun i=>(F x).g i v) ∧ S∩π ⁻¹' {v}=range (fun i=>(F x).g i v)}
  have mem (x:frameBase S π):x.val∈U x:=mem_interior_iff_mem_nhds.mpr (F x).good
  obtain ⟨T,tc,cov⟩:=isOpen_iUnion_countable U (fun _=>isOpen_interior)
  have nz:T.Nonempty:=by
    by_contra! no
    obtain ⟨x,hx⟩:=non
    have h:x∈⋃i,U i:=mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
    rw [←cov,no] at h;simp at h
  obtain ⟨f,ran⟩:=tc.exists_eq_range nz
  let V i:=U (f i)
  have cover:frameBase S π⊆⋃i,V i:=by
    intro x hx;have h:x∈⋃i,U i:=mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩
    rw [←cov,ran] at h;simpa only [Set.biUnion_range] using h
  let P i:=frameBase S π∩disjointed V i
  refine ⟨⟨V,P,(fun i=>(F (f i)).J),(fun i=>(F (f i)).g),fun _=>isOpen_interior,
    fun i=>(frameBase_open S π).measurableSet.inter (MeasurableSet.disjointed (fun _=>isOpen_interior.measurableSet) i),
    fun i=>(inter_subset_right.trans (disjointed_subset V i)),
    pairwise_disjoint_mono (disjoint_disjointed V) (fun _=>inter_subset_right),?_,?_⟩⟩
  · change frameBase S π=⋃i,frameBase S π∩disjointed V i
    rw [←inter_iUnion,iUnion_disjointed,inter_eq_left.mpr cover]
  · intro i v hv;exact interior_subset (s:={v|(∀j,AnalyticAt ℂ ((F (f i)).g j) v) ∧ Function.Injective (fun j=>(F (f i)).g j v) ∧ S∩π ⁻¹' {v}=range (fun j=>(F (f i)).g j v)}) hv

abbrev TraceBank.Index {S:Set (Vec n)} {π:Vec n→Vec e} (B:TraceBank S π):=Σi:ℕ,↥(B.J i)

theorem TraceBank.graphs {S:Set (Vec n)} {π:Vec n→Vec e} (B:TraceBank S π):
    (∀i:B.Index,ContDiffOn ℂ 1 (B.g i.1 i.2) (B.Ω i.1)) ∧
    (∀i:B.Index,InjOn (B.g i.1 i.2) (B.part i.1)) ∧
    (∀i:B.Index,MapsTo (B.g i.1 i.2) (B.part i.1) S) ∧
    Pairwise (Disjoint on (fun i:B.Index=> B.g i.1 i.2 '' (B.part i.1))):=by
  have hit (i:B.Index) (v) (hv:v∈B.part i.1):B.g i.1 i.2 v∈S∩π ⁻¹' {v}:=
    (B.charts _ _ (B.sub _ hv)).2.2 ▸ mem_range_self _
  refine ⟨fun i v hv=>((B.charts _ v hv).1 i.2).contDiffAt.contDiffWithinAt,?_,fun i v hv=>(hit _ _ hv).1,?_⟩
  · intro i x hx y hy eq
    exact (show π _=x from (hit i x hx).2).symm.trans ((congrArg π eq).trans (hit i y hy).2)
  · intro i j ne
    rw [Function.onFun,Set.disjoint_left];rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    have xy:y=x:=(show π _=y from (hit j y hy).2).symm.trans ((congrArg π eq).trans (hit i x hx).2)
    subst y
    by_cases ij:i.1=j.1
    · obtain ⟨i,k⟩:=i;obtain ⟨j,l⟩:=j;change i=j at ij;subst j
      have kl:= (B.charts i x (B.sub i hx)).2.1 eq
      exact ne (by cases kl;rfl)
    · exact Set.disjoint_left.mp (B.sep ij) hx hy

end EAC.ResultI.Weighted15
end
