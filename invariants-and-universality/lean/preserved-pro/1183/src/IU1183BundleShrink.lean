module
public import IU1183Bundle
public import IU1183BundleSqueeze
public import IU1183CollapseSpaceComplete
public import IU1183ShrinkFix
@[expose] public section
open Set Function Topology TopologicalSpace Filter Metric
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bundle
universe w u v
set_option maxHeartbeats 2000000

variable {Y : Type u} [MetricSpace Y] [IsCompletelyMetrizableSpace Y] [Nonempty Y]
    {X : Type v} [MetricSpace X]

/-- Relative shrinking of the bundle with fiber the product of Y and
its metric cone model. Conjugate a vertical squeeze followed by bottom
compression. On the compressed region the final conjugation is trivial. -/
theorem shrink (h : ControlledCollapse.{w} Y) (y₀ : Y) {K : Set X}
    (hk : IsClosed K) (hn : K.Nonempty)
    (move : ∀ R : Set (X × X), (∀ x, R ∈ 𝓝 (x,x)) →
      ∃ (N : Set X) (G : (X × MetricCone (BoundaryHilbert Y)) ≃ₜ
        (X × MetricCone (BoundaryHilbert Y))),
        IsClosed N ∧ K ⊆ interior N ∧ (∀ p, (p.1,(G p).1) ∈ R) ∧
        (∀ p, p.2.val.1 ≤ 1/3 → G p = p) ∧
        (∀ x t, (x,Cone.rim t) ∉ G '' (N ×ˢ univ))) :
    let E := BoundaryHilbert Y
    letI : Nonempty (MetricCone E) := ⟨coneVertex E⟩
    letI : IsCompletelyMetrizableSpace (MetricCone E) := Collapse.cone_complete E
    ShrinksFix (project (Z := Y × MetricCone E) K) {p | p.2 = (y₀,coneVertex E)} := by
  intro E
  let : Nonempty (MetricCone E) := ⟨coneVertex E⟩
  let : IsCompletelyMetrizableSpace (MetricCone E) := Collapse.cone_complete E
  let Z := Y × MetricCone E
  intro R hR S hS
  obtain ⟨O,Q,ho,ko,dQ,close⟩ := control K hk S hS
  obtain ⟨W,hw,kw,wo⟩ := normal_exists_closure_subset hk ho ko
  obtain ⟨P,hp,kp,pw⟩ := normal_exists_closure_subset hk hw kw
  obtain ⟨T,ε,D,pT,zT,oT,ce,pe,_,dD,sm⟩ :=
    bottom_control h y₀ (closure W) O isClosed_closure ho wo R hR
  let B := (closure P)ᶜ ×ˢ (univ : Set X) ∪ (univ : Set X) ×ˢ W
  have dB (x : X) : B ∈ 𝓝 (x,x) := by
    apply ((isClosed_closure.isOpen_compl.prod isOpen_univ).union
      (isOpen_univ.prod hw)).mem_nhds
    by_cases hx : x ∈ closure P
    · exact Or.inr ⟨mem_univ _,pw hx⟩
    exact Or.inl ⟨hx,mem_univ _⟩
  obtain ⟨N,G,cn,kn,hg,fix,miss⟩ := move ((Q ∩ D) ∩ B)
    (fun x => inter_mem (inter_mem (dQ x) (dD x)) (dB x))
  let A := G '' ((N ∩ closure P) ×ˢ (univ : Set (MetricCone E)))
  have ca : IsClosed A :=
    G.isClosedMap _ ((cn.inter isClosed_closure).prod isClosed_univ)
  have sub : A ⊆ closure W ×ˢ univ := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨subset_closure (((hg z).2.resolve_left (fun t => t.1 hz.1.2)).2),mem_univ _⟩
  have ma : ∀ x t, (x,Cone.rim t) ∉ A := by
    rintro x t ⟨z,hz,e⟩
    exact miss x t ⟨z,⟨hz.1.1,hz.2⟩,e⟩
  obtain ⟨H,pH,sq,out,zH⟩ := squeeze A ca ma ε ce pe (closure W) O
    isClosed_closure ho wo sub
  let J := act Y G
  let f := ((J.trans H).trans T).trans J.symm
  have jf (p) : J (f p) = T (H (J p)) := J.apply_symm_apply _
  have hJ (p : X × Z) : (p.1,(J p).1) ∈ Q ∩ D := (hg (p.1,p.2.2)).1
  refine ⟨f,?_,?_,?_⟩
  · rintro ⟨x,z⟩ (hz : z = (y₀,coneVertex E))
    subst z
    have j0 : J (x,y₀,coneVertex E) = (x,y₀,coneVertex E) :=
      act_fixed fix _ (show (0:ℝ) ≤ 1/3 by norm_num)
    apply J.injective
    change J (f (x,y₀,coneVertex E)) = J (x,y₀,coneVertex E)
    rw [jf,j0,zH,zT]
  · intro p
    by_cases hz : (J p).1 ∈ O
    · refine close p (f p) _ hz (hJ p).1 ?_
      have e := (hJ (f p)).1
      rw [jf,pT,pH] at e
      exact e
    · have he : f p = p := by
        apply J.injective
        rw [jf,out _ hz,oT _ hz]
      rw [he]
      exact mem_of_mem_nhds (hS _)
  · intro z
    by_cases hz : pr z ∈ K
    · obtain ⟨U,hu,near⟩ := sm (pr z)
      let V := (interior N ∩ P) ∩ U
      have hv : V ∈ 𝓝 (pr z) := inter_mem
        (inter_mem (isOpen_interior.mem_nhds (kn hz)) (hp.mem_nhds (kp hz))) hu
      let l (p : X × Z) := H (J p)
      have bound (p : X × Z) (hv' : p.1 ∈ V) :
          (p.1,(l p).1) ∈ D ∧ (l p).1 ∈ closure W ∧
          (l p).2.2.val.1 ≤ ε ((l p).1,(l p).2.1) := by
        have ha : ((J p).1,(J p).2.2) ∈ A :=
          mem_image_of_mem G (show (p.1,p.2.2) ∈ (N ∩ closure P) ×ˢ univ from
            ⟨⟨interior_subset hv'.1.1,subset_closure hv'.1.2⟩,mem_univ _⟩)
        refine ⟨?_,?_,sq _ ha⟩
        · unfold l
          rw [pH]
          exact (hJ p).2
        · unfold l
          rw [pH]
          exact (sub ha).1
      have de (p : X × Z) (hl : (T (l p)).2.2.val.1 ≤ 1/3) : f p = T (l p) :=
        J.injective ((jf p).trans (act_fixed fix _ hl).symm)
      refine ⟨pr ⁻¹' V,continuous_pr.continuousAt hv,?_⟩
      intro x y hx hy
      have ax : x.1 ∈ V := hx
      have ay : y.1 ∈ V := hy
      obtain ⟨dx,wx,ex⟩ := bound x ax
      obtain ⟨dy,wy,ey⟩ := bound y ay
      obtain ⟨e,lx,ly⟩ := near (l x) (l y) x.1 ax.2 y.1 ay.2 dx dy wx wy ex ey
      rw [de x lx,de y ly]
      exact e
    · obtain ⟨q,_,hq⟩ := away hk hn z hz
      obtain ⟨U,hu,qu,sub⟩ := exists_nhds_square (hR (f q))
      obtain ⟨V,hv,h⟩ := hq (f ⁻¹' U) (f.continuous.continuousAt (hu.mem_nhds qu))
      exact ⟨V,hv,fun _ _ hx hy => sub ⟨h hx,h hy⟩⟩

#check shrink
#print axioms shrink
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Bundle
end
