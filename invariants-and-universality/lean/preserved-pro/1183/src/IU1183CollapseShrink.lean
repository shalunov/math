module
public import IU1183SourceControl
public import IU1183ShrinkFix
public import IU1183Squeeze
public import IU1183CollapseControl
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
open scoped Cardinal lp
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe w u v
set_option maxHeartbeats 1200000

namespace Collapse
variable {Y : Type u} [MetricSpace Y]

/-- Conjugating the vertical squeeze gives exact stationarity wherever the
intermediate base point lies outside O. Near K the inverse conjugation
acts trivially on the squeezed image. The vertex section stays fixed. -/
theorem shrink (h : RecognitionData.{w} Y) (m : LocalMotion Y)
    {K : Set Y} (hk : StrongZ K) (hn : K.Nonempty) :
    ShrinksFix (project (E := BoundaryHilbert Y) K) {p | p.2.val.1 = 0} := by
  let E := BoundaryHilbert Y
  intro R hR S hS
  obtain ⟨ε,D,ce,pe,le,dD,sm⟩ := source_control R hR
  obtain ⟨O,Q,ho,ko,dQ,close⟩ := control K hk.1 S hS
  obtain ⟨W,hw,kw,wo⟩ := normal_exists_closure_subset hk.1 ho ko
  obtain ⟨P,hp,kp,pw⟩ := normal_exists_closure_subset hk.1 hw kw
  let B := (closure P)ᶜ ×ˢ (univ : Set Y) ∪ (univ : Set Y) ×ˢ W
  have dB (y : Y) : B ∈ 𝓝 (y,y) := by
    apply ((isClosed_closure.isOpen_compl.prod isOpen_univ).union
      (isOpen_univ.prod hw)).mem_nhds
    by_cases hy : y ∈ closure P
    · exact Or.inr ⟨mem_univ _,pw hy⟩
    · exact Or.inl ⟨hy,mem_univ _⟩
  obtain ⟨a,N,G,_,_,cn,kn,_,_,_,_,_,hg,fix,miss⟩ :=
    h.controlled_avoidance m K hk ((Q ∩ D) ∩ B)
      (fun y => inter_mem (inter_mem (dQ y) (dD y)) (dB y))
  let A := G '' ((N ∩ closure P) ×ˢ (univ : Set (MetricCone E)))
  have ca : IsClosed A :=
    G.isClosedMap _ ((cn.inter isClosed_closure).prod isClosed_univ)
  have sub : A ⊆ closure W ×ˢ univ := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨subset_closure (((hg z).2.resolve_left (fun t => t.1 hz.1.2)).2),mem_univ _⟩
  have ma : ∀ y t, (y,Cone.rim t) ∉ A := by
    rintro y t ⟨z,hz,e⟩
    exact miss y t ⟨z,⟨hz.1.1,hz.2⟩,e⟩
  obtain ⟨H,pH,sq,out,low⟩ := squeeze_closed A ca ma ε ce pe (closure W) O
    isClosed_closure ho wo sub
  let f := (G.trans H).trans G.symm
  have gf (p) : G (f p) = H (G p) := G.apply_symm_apply _
  refine ⟨f,?_,?_,?_⟩
  · intro p hz
    have ht : p.2.val.1 = 0 := hz
    apply G.injective
    change G (f p) = G p
    rw [gf,fix p (ht.trans_le (by norm_num))]
    refine Prod.ext (pH _) (Subtype.ext ?_)
    have eq (q : MetricCone E) (hq : q.val.1 ≤ 0) : q.val = (0,0) :=
      dist_eq_zero.mp (le_antisymm ((Cone.vertex_dist q).trans_le hq) dist_nonneg)
    exact (eq _ ((low p).trans_eq ht)).trans (eq _ ht.le).symm
  · intro p
    by_cases hz : (G p).1 ∈ O
    · refine close p (f p) _ hz (hg p).1.1 ?_
      have e := (hg (f p)).1.1
      rw [gf,pH] at e
      exact e
    · have he : f p = p := G.injective ((gf p).trans (out _ hz))
      rw [he]
      exact mem_of_mem_nhds (hS _)
  · intro z
    by_cases hz : pr z ∈ K
    · obtain ⟨U,hu,near⟩ := sm (pr z)
      let V := (interior N ∩ P) ∩ U
      have hv : V ∈ 𝓝 (pr z) := inter_mem
        (inter_mem (isOpen_interior.mem_nhds (kn hz)) (hp.mem_nhds (kp hz))) hu
      have bound (p : Y × MetricCone E) (hp : p.1 ∈ V) :
          (p.1,(f p).1) ∈ D ∧ (f p).2.val.1 < ε (f p).1 := by
        have low' := sq (G p) (mem_image_of_mem G
          (show p ∈ (N ∩ closure P) ×ˢ (univ : Set (MetricCone E)) from
            ⟨⟨interior_subset hp.1.1,subset_closure hp.1.2⟩,mem_univ _⟩))
        have he : f p = H (G p) := G.injective
          ((gf p).trans (fix _ (low'.le.trans (le _))).symm)
        rw [he,pH]
        exact ⟨(hg p).1.2,low'⟩
      refine ⟨pr ⁻¹' V,continuous_pr.continuousAt hv,?_⟩
      intro x y hx hy
      have ax : x.1 ∈ V := hx
      have ay : y.1 ∈ V := hy
      exact near _ _ _ ax.2 _ ay.2 (bound x ax).1 (bound y ay).1 (bound x ax).2 (bound y ay).2
    · obtain ⟨q,_,hq⟩ := away hk.1 hn z hz
      obtain ⟨U,hu,qu,sub⟩ := exists_nhds_square (hR (f q))
      obtain ⟨V,hv,h⟩ := hq (f ⁻¹' U) (f.continuous.continuousAt (hu.mem_nhds qu))
      exact ⟨V,hv,fun _ _ hx hy => sub ⟨h hx,h hy⟩⟩
#print axioms shrink
end Collapse
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

