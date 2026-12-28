import GateWires1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}
variable (U : Space M) {X Y Z W D A B E P G K F S H I L R J Q V T C O a b c n i j k m x y z w : ZFSet.{u}}

variable {p : GateFrame M a b Y} (d : GateRows p Z S I J K H)

include U d in
theorem GateRows.flatten :
    ∃ B ∈ M, IsFunc grid a B ∧ ∀ i n x F, pair i F ∈ H → pair n x ∈ F → pair (pair i n) x ∈ B := by
  let B := relation grid a (fun z x => ∃ i ∈ omega, ∃ n ∈ omega, ∃ F ∈ p.T,
    z = pair i n ∧ pair i F ∈ H ∧ pair n x ∈ F)
  have w := (two d.mh p.ranks.1).cons p.wm
  have g := U.prod p.wm p.wm
  have v := (w.cons p.am).cons g
  have m : B ∈ M := relation_mem U g p.am w (by space_def U v)
  have k (i n x F) (u : pair i F ∈ H) (l : pair n x ∈ F) : pair (pair i n) x ∈ B := by
    obtain ⟨t,y⟩ := pair_mem_prod.mp (d.fh.1 u)
    obtain ⟨a,b⟩ := pair_mem_prod.mp (((p.ranks.2 _).mp y).2.1 l)
    exact rel_mem.mpr ⟨pair_mem_prod.mpr ⟨t,a⟩,b,_,t,_,a,_,y,rfl,u,l⟩
  refine ⟨_,m,⟨fun _ e => (mem_sep.mp e).1,?_⟩,k⟩
  intro z q
  obtain ⟨i,a,n,b,rfl⟩ := mem_prod.mp q
  obtain ⟨F,f,_⟩ := d.fh.2 _ a
  have e := ((p.ranks.2 _).mp (pair_mem_prod.mp (d.fh.1 f)).2).2
  obtain ⟨x,l,_⟩ := e.2 _ b
  refine ⟨_,k _ _ _ _ f l,fun y m => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,t,u,w⟩ := rel_mem.mp m
  obtain ⟨rfl,rfl⟩ := pair_inj.mp t
  obtain rfl := func_single d.fh f u
  exact func_single e w l

include U in
theorem lift_rank (p : GateFrame M a b Y) (bm : B ∈ M) (f : IsFunc grid a B) :
    ∃ F ∈ p.T,
      (∀ i n u x, Wire p.ptr i n u → pair (pair i n) x ∈ B → pair u x ∈ F) ∧
      (∀ u x, pair u x ∈ F → ∀ y, pair ∅ y ∈ F → UsedWire p.ptr u → x ∈ y) := by
  obtain ⟨k,t,h⟩ := p.limit _ bm f
  let F := relation omega a (fun u x =>
    (∃ z ∈ grid, pair z u ∈ p.ptr ∧ pair z x ∈ B) ∨ (x = k ∧ ¬ ∃ z ∈ grid, pair z u ∈ p.ptr))
  have g := U.prod p.wm p.wm
  have w := ((two bm p.pm).cons g).cons (U.down p.am t)
  have v := (w.cons p.am).cons p.wm
  have fm : F ∈ M := relation_mem U p.wm p.am w (by space_def U v)
  have l {z u x} (n : pair z u ∈ p.ptr) (m : pair z x ∈ B) : pair u x ∈ F :=
    rel_mem.mpr ⟨(pair_mem_prod.mp (p.addr.1.1 n)).2,(pair_mem_prod.mp (f.1 m)).2,
      .inl ⟨_,(pair_mem_prod.mp (f.1 m)).1,n,m⟩⟩
  refine ⟨F,(p.ranks.2 _).mpr ⟨fm,fun _ i => (mem_sep.mp i).1,?_⟩,fun _ _ _ _ n m => l n m,?_⟩
  · intro u i
    by_cases e : ∃ z ∈ grid, pair z u ∈ p.ptr
    · obtain ⟨z,q,m⟩ := e
      obtain ⟨x,b,_⟩ := f.2 z q
      refine ⟨_,l m b,fun y a => ?_⟩
      rcases (rel_mem.mp a).2.2 with ⟨_,_,j,r⟩|⟨_,d⟩
      · obtain rfl := p.addr.2 _ _ _ m j
        exact func_single f r b
      exact (d ⟨_,q,m⟩).elim
    exact ⟨k,rel_mem.mpr ⟨i,t,.inr ⟨rfl,e⟩⟩,fun _ a =>
      ((rel_mem.mp a).2.2.resolve_left (fun ⟨_,z,m,_⟩ => e ⟨_,z,m⟩)).1⟩
  rintro u x m y n ⟨i,j,r,q,o⟩
  rcases (rel_mem.mp n).2.2 with ⟨_,_,m,_⟩|⟨rfl,_⟩
  · exact (p.reserved _ m).elim
  rcases (rel_mem.mp m).2.2 with ⟨_,_,_,m⟩|⟨_,d⟩
  · exact h _ _ m
  exact (d ⟨_,pair_mem_prod.mpr ⟨j,q⟩,o⟩).elim

end IU1634.Internal
