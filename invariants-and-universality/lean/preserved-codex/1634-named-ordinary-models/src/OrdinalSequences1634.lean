import ChainPreserve1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {X Y S K : ZFSet.{u}}

include B in
theorem Ground.graph_bound {F} (hx : X ∈ M) (hy : Y ∈ M) (hf : F ∈ M)
    (w : OrdinalSet X) (f : IsFunc X Y F) : Below M F X := by
  let D := relation X F (fun x z => ∃ y ∈ M, z = pair x y)
  have dm : D ∈ M := B.rel hx hf (by internal_def)
  refine B.reverse hf hx dm ?_ ?_ w hx (B.idBound hx)
  · intro z u
    obtain ⟨x,a,y,b,rfl⟩ := mem_prod.mp (f.1 u)
    exact ⟨x,a,rel_mem.mpr ⟨a,u,_,B.transitive hy b,rfl⟩⟩
  intro x y z u v
  obtain ⟨_,i,_,_,rfl⟩ := rel_mem.mp u
  obtain ⟨_,j,_,_,rfl⟩ := rel_mem.mp v
  exact pair_inj.mpr ⟨rfl,func_single f i j⟩

include B in
theorem StepBound.sequences (h : StepBound M S K) :
    ∃ D, Sequences M omega K D ∧ EqualSize M D K := by
  obtain ⟨D,d⟩ := B.space.sequences B.nat h.mem
  have hk := h.mem
  have w := B.nat
  have k := h.square B
  have t := k.mul B w hk (k.omega_le B) (B.idBound hk)
  have a : Below M D K := h.subsets B (B.space.prod w hk) d.1 w (h.base.omega_le B) t (by
    intro F u
    obtain ⟨m,f⟩ := (d.2 _).mp u
    exact ⟨f.1,B.graph_bound w hk m B.natInfinite.1.1 f⟩)
  let R := relation K D (fun y f => ∀ x ∈ M, x ∈ omega → pair x y ∈ f)
  have m : R ∈ M := B.rel hk d.1 (by internal_def)
  refine ⟨D,d,internal_balance B.space d.1 hk a ⟨R,m,⟨fun _ t => (mem_sep.mp t).1,?_⟩,?_⟩⟩
  · intro y u
    let F := relation omega K (fun _ z => y = z)
    have ym := B.transitive hk u
    have fm : F ∈ M := B.rel w hk (by internal_def)
    have f : IsFunc omega K F := ⟨fun _ e => (mem_sep.mp e).1,
      fun _ v => ⟨y,rel_mem.mpr ⟨v,u,rfl⟩,fun _ t => (rel_mem.mp t).2.2.symm⟩⟩
    refine ⟨F,rel_mem.mpr ⟨u,(d.2 F).mpr ⟨fm,f⟩,fun _ _ e => rel_mem.mpr ⟨e,u,rfl⟩⟩,?_⟩
    intro G p
    obtain ⟨_,gc,z⟩ := rel_mem.mp p
    have g := ((d.2 G).mp gc).2
    apply ZFSet.ext
    intro b
    constructor
    · intro e
      obtain ⟨x,v,t,i,rfl⟩ := mem_prod.mp (g.1 e)
      exact rel_mem.mpr ⟨v,i,func_single g (z x (B.transitive w v) v) e⟩
    intro e
    obtain ⟨x,v,t,_,rfl⟩ := mem_prod.mp (f.1 e)
    exact (rel_mem.mp e).2.2 ▸ z x (B.transitive w v) v
  intro x y f u v
  obtain ⟨_,fc,l⟩ := rel_mem.mp u
  have z := B.transitive w omega_zero
  exact func_single ((d.2 _).mp fc).2 (l _ z omega_zero)
    ((rel_mem.mp v).2.2 _ z omega_zero)

end IU1634.Internal
