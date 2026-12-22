module
public import ThomProjection14
public import ScalarCircuit14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns EAC.ResultI.Count.HP.Uniform Uniform.SurfaceCount Uniform.SurfaceSigns Geo
variable {S I : Type} {n : ℕ}
def circuitRing (S : Type) : Params (S×ℝ) where
  test f := ∃g : Circuit.Code S, ∀x t,f (x,t)=g.run x t
  const a := ⟨.var (some (fun _=>a)),fun _ _=>rfl⟩
  add := by rintro f g ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨.bin .add a b,fun x t=>congrArg₂ (·+·) (ha x t) (hb x t)⟩
  mul := by rintro f g ⟨a,ha⟩ ⟨b,hb⟩; exact ⟨.bin .mul a b,fun x t=>congrArg₂ (·*·) (ha x t) (hb x t)⟩
theorem circuit_control (S : Type) : ControlledRing (circuitRing S) := by
  rintro f ⟨g,hg⟩; obtain ⟨K,hK⟩ := g.uniform
  refine ⟨fun x=>?_,K,fun x=>?_⟩
  · simp_rw [hg];exact continuousOn_univ.mp (g.analytic x).continuousOn
  simp_rw [hg];exact hK x
theorem circuit_formula {P : S×ℝ→Prop} {U : Set (S×ℝ→ℂ)}
    (hu : Path.RealSigns.Inputs U (circuitRing S) id) (h : Form false U P) :
    BoundaryFinite P := algebraic_projection (circuit_control S) hu h

def shadow (F : (I→ℝ)→Set (Space (n+1))) (q : I→ℝ) (v : ℝ→Space n) :=
  {y | ∃t,Local.put y (v t)∈F q}
theorem thin_roots {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F) :
    ∃L : Finset (Equation I n),∀q (v : ℝ→Space n), interior (shadow F q v)=∅ →
      ∀t y,Local.put y (v t)∈F q → ∃p∈L,sp p q (v t)≠0 ∧ (sp p q (v t)).eval y=0 := by
  classical
  obtain ⟨L,hL⟩ := sign_list (eliminate (projection tarski_query) hf _ id sign_inputs)
  refine ⟨L,fun q v thin t y hy=>?_⟩
  by_contra! hn
  have event : ∀ᶠ s in 𝓝 y, ∀p∈L,0<(sp p q (v t)).eval s ↔ 0<(sp p q (v t)).eval y := by
    apply (eventually_all_finset L).mpr
    intro p hp;let pol := sp p q (v t)
    by_cases n : pol=0
    · simp [pol] at n; simp [n]
    have e := hn p hp n
    rcases e.lt_or_gt with neg|pos
    · exact (pol.continuous.continuousAt.eventually (gt_mem_nhds neg)).mono fun _ hl=>iff_of_false hl.not_gt neg.not_gt
    exact (pol.continuous.continuousAt.eventually (lt_mem_nhds pos)).mono fun _ hl=>iff_of_true hl pos
  have bad : y∈interior (shadow F q v) := by
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [event] with z ht
    exact ⟨t,(hL (q,Local.put z (v t)) (q,Local.put y (v t)) ht).mpr hy⟩
  rwa [thin] at bad

theorem single_witness_bounded {A : Params (S×ℝ)} (H : ControlledRing A) {q : S→I→ℝ} {v : S→ℝ→Space n}
    (hq : ∀i,A.test (fun z : S×ℝ=>q z.1 i)) (hv : ∀i,A.test (fun z : S×ℝ=>v z.1 z.2 i))
    {F : (I→ℝ)→Set (Space (n+1))} (hf : Format false F) :
    ∃K,∀x,interior (shadow F (q x) (v x))=∅ →
       Size (fun y=> |y|≤1 ∧ y∈shadow F (q x) (v x)) K := by
  classical
  obtain ⟨L,root⟩ := thin_roots hf
  let J := Σp:L, Fin (p.val.natDegree+1)→Fin 3
  let D := fun (k:J) x t=>v x t∈domain F k.1.val k.2 (q x)
  let g := fun (k:J) x t=>height F k.1.val k.2 (q x) (v x t)
  have hD (k:J) : BoundaryFinite (fun z:S×ℝ=>D k z.1 z.2) :=
    controlled_path H hq hv (domain_form hf _ _)
  have hc (x:S) : Continuous (v x) := continuous_pi fun i=>(H _ (hv i)).1 x
  have cg (k:J) (x:S) : ContinuousOn (g k x) {t|D k x t} :=
    (height_cont F _ _ (q x)).comp (hc x).continuousOn (fun _ ht=>ht)
  have inside (k:J) (x:S) : g k x '' {t|D k x t} ⊆ shadow F (q x) (v x) := by
    rintro _ ⟨t,ht,rfl⟩;exact ⟨t,(height_spec ht).2.1⟩
  choose b hb using fun k:J=>branch_size (hD k) (g k)
  obtain ⟨M,hM⟩ := Finite.bddAbove_range b
  refine ⟨Fintype.card J*M,fun x thin=>?_⟩
  apply Size.cover (fun k:J=>fun y=>y∈g k x '' {t|D k x t})
  · rintro y ⟨hy,t,hit⟩
    obtain ⟨p,hp,hn,hr⟩ := root (q x) (v x) thin t y hit
    let tag := fun k:Fin (p.natDegree+1)=>sgn3 (jetVal p k (q x) (v x t,y))
    have yes : FiberRule F p tag (q x) (v x t) y := ⟨hy,hit,hn,hr,fun _=>rfl⟩
    exact ⟨⟨⟨p,hp⟩,tag⟩,t,⟨y,yes⟩,height_eq yes⟩
  intro k
  exact (hb k x (cg k x) (subset_empty_iff.mp (thin ▸ interior_mono (inside k x)))).mono (hM (mem_range_self k))
end EAC.ResultI.Count.HP.Local.Real14.Pfaff
