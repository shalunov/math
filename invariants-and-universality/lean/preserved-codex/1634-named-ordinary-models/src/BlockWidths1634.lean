import BlockCells1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t I V : ZFSet.{u}}

structure Palette (M a b V : ZFSet.{u}) : Prop where
  size : AtMost M b V
  sub : ∀ A ∈ V, A ⊆ b
  contains : ∀ A ∈ M, A ⊆ b → Below M A a → A ∈ V

def BlockCells (c V : ZFSet.{u}) := prod (prod digits c) V

include B in
theorem palette_exists (v : StepBound M a b) : ∃ V, Palette M a b V := by
  obtain ⟨D,m,k,e⟩ := v.small_sets B v.mem (B.idBound v.mem) v.base.mem (B.idBound v.base.mem)
  obtain ⟨W,w⟩ := B.space.power v.mem
  let V := ZFSet.sep (fun x => x ∈ W) D
  have wm := w.1
  have vm : V ∈ M := B.sep m (by internal_def)
  have t : AtMost M b D := ⟨m,k⟩
  exact ⟨V,t.subset B v.mem vm (fun _ h => (mem_sep.mp h).1),
    fun _ h => ((w.2 _).mp (mem_sep.mp h).2).2,fun _ a s b =>
      mem_sep.mpr ⟨e _ a s b,(w.2 _).mpr ⟨a,s⟩⟩⟩

include B in
theorem block_widths (v : Levels M l a b c t) (p : Palette M a b V)
    (im : I ∈ M) (h : ∀ i ∈ I, Block M c b a i) :
    BoundedRows M b I (BlockCells c V) (relation I (BlockCells c V) (BanTest M b)) ∧
    BoundedRows M a I (BlockCells c V) (relation I (BlockCells c V) (RowTest M b)) := by
  have k := v.steps B
  have r := k.2.1.base
  have s := k.2.2.base
  have cm := B.space.prod B.bits v.third.1
  have xm := B.space.prod cm p.size.1
  have m := (cells_in B im xm v.second.1).1
  have domain (i) (u : i ∈ I) : ∃ D, AtMost M a D ∧ D ⊆ prod digits c ∧
      ∀ j x y, ActiveRow M i j x y → j ∈ D := by
    obtain ⟨_,_,rfl,⟨d,dm,_,_,rfl,o⟩,⟨e,em,_,_,rfl,l⟩,_⟩ := h i u
    have a' := k.2.1.reduce B dm o.2.1
    have b' := B.compose em r.mem (k.1.reduce B em l.2.1) (r.omega_le B)
    have c' := r.sum B dm em a' b'
    refine ⟨prod digits (d ∪ e),⟨B.space.prod B.bits (B.space.union dm em),
      r.mul B B.bits (B.space.union dm em) (r.digits_le B) c'⟩,?_,fun _ _ _ => active_sub⟩
    intro z j
    obtain ⟨g,x,i,y,rfl⟩ := mem_prod.mp j
    exact pair_mem_prod.mpr ⟨x,(mem_union.mp y).elim (fun t => o.1 t) (fun t => l.1 t)⟩
  constructor
  · intro i u
    obtain ⟨D,d,w,e⟩ := domain i u
    have t := (d.up B k.2.1).times B p.size s
    refine ⟨_,t.1,?_,t.2,?_⟩
    · intro z l
      obtain ⟨x,t,y,g,rfl⟩ := mem_prod.mp l
      exact pair_mem_prod.mpr ⟨w t,g⟩
    intro z l q
    obtain ⟨_,_,j,_,A,_,rfl,_,_,_,_,y,_⟩ := rel_mem.mp q
    exact pair_mem_prod.mpr ⟨e _ _ _ y,(pair_mem_prod.mp l).2⟩
  intro i u
  obtain ⟨D,d,w,e⟩ := domain i u
  let L := relation I (BlockCells c V) (RowTest M b)
  let E := ZFSet.sep (fun x => pair i x ∈ L) (BlockCells c V)
  have j := B.transitive im u
  have em : E ∈ M := B.sep xm (by internal_def)
  let F := relation D E (fun y z => ∃ A ∈ M, z = pair y A)
  have fm : F ∈ M := B.rel d.1 em (by internal_def)
  refine ⟨E,em,fun _ t => (mem_sep.mp t).1,B.image_bound r d.1 em fm d.2 ?_ ?_,
    fun _ a b => mem_sep.mpr ⟨a,b⟩⟩
  · intro y z z' t t'
    obtain ⟨_,a,A,_,rfl⟩ := rel_mem.mp t
    obtain ⟨_,by',A',_,rfl⟩ := rel_mem.mp t'
    obtain ⟨x,m'⟩ := mem_sep.mp a
    obtain ⟨x',n'⟩ := mem_sep.mp by'
    have info {W} (l : pair i (pair y W) ∈ L) : Known M b i y W := by
      obtain ⟨_,_,_,_,_,_,e,k⟩ := rel_mem.mp l
      obtain ⟨rfl,rfl⟩ := pair_inj.mp e
      exact k
    exact pair_inj.mpr ⟨rfl,known_unique B v.second.1
      (p.sub _ (pair_mem_prod.mp x).2) (p.sub _ (pair_mem_prod.mp x').2) (info m') (info n')⟩
  intro z l
  obtain ⟨_,_,y,_,A,am,rfl,_,_,_,_,u,_⟩ := rel_mem.mp (mem_sep.mp l).2
  exact ⟨_,e _ _ _ u,rel_mem.mpr ⟨e _ _ _ u,l,A,am,rfl⟩⟩

end IU1634.Internal
