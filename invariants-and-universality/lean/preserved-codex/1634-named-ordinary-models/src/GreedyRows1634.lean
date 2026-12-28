import PlainChain1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {b c X E : ZFSet.{u}}

/-- A maximal separated subset chosen inside the ground. The assumed width
bounds the length of an unsuccessful search. -/
def SeparatedSet (X E D : ZFSet.{u}) :=
  D ⊆ X ∧ ∀ x ∈ D, ∀ y ∈ D, pair x y ∈ E → x = y

def Eligible (M X E D x : ZFSet.{u}) :=
  x ∈ X ∧ ∀ y ∈ M, y ∈ D → pair x y ∉ E

include B in
theorem maximal_ground (v : StepBound M b c) (r : Ranked M X) (em : E ∈ M)
    (refl : ∀ x ∈ X, pair x x ∈ E)
    (symm : ∀ x ∈ X, ∀ y ∈ X, pair x y ∈ E → pair y x ∈ E)
    (limit : ∀ D ∈ M, SeparatedSet X E D → Below M D b) :
    ∃ D ∈ M, SeparatedSet X E D ∧ ∀ x ∈ X, ∃ y ∈ D, pair x y ∈ E := by
  obtain ⟨W,w⟩ := B.space.power r.1
  have xm := r.1
  let I := ZFSet.sep (fun D => ∃ x ∈ M, Eligible M X E D x) W
  have im : I ∈ M := B.sep w.1 (by unfold Eligible; internal_def)
  let L := relation I X (Eligible M X E)
  have lm : L ∈ M := B.rel im xm (by unfold Eligible; internal_def)
  obtain ⟨F,fm,f,h⟩ := Ranked.pick B r im lm (by
    intro D d
    obtain ⟨x,_,k⟩ := (mem_sep.mp d).2
    exact ⟨_,k.1,rel_mem.mpr ⟨d,k.1,k⟩⟩)
  have o := v.next.2.1.1
  obtain ⟨Z,zm,z⟩ := B.cumulative v.mem o xm fm
  let D := PastRows M X Z c
  have dm : D ∈ M := B.past xm zm v.mem
  have sub : D ⊆ X := fun _ i => (mem_sep.mp i).1
  have apart {i j x y} (u : i ∈ c) (a : x ∈ X) (b : y ∈ X)
      (l : j ∈ i) (s : pair i x ∈ Z) (t : pair j y ∈ Z) : pair x y ∉ E :=
    (rel_mem.mp (h ((z _ u _ a).mp s))).2.2.2 y (B.transitive xm b)
      (mem_sep.mpr ⟨b,j,B.transitive v.mem (o.1 _ u _ l),l,t⟩)
  have sep : SeparatedSet X E D := by
    refine ⟨sub,?_⟩
    intro x a y b t
    obtain ⟨k,i,_,l,p⟩ := mem_sep.mp a
    obtain ⟨n,j,_,u,q⟩ := mem_sep.mp b
    rcases o.2.2 _ l _ u with s | s | s
    · exact (apart u n k s q p (symm _ k _ n t)).elim
    · subst j
      exact func_single f ((z _ l _ k).mp p) ((z _ l _ n).mp q)
    exact (apart l k n s p q t).elim
  refine ⟨D,dm,sep,?_⟩
  intro x a
  by_contra no
  let A := relation c D (fun i y => pair i y ∈ Z)
  have am : A ∈ M := B.rel v.mem dm (by internal_def)
  apply v.next.2.1.2 _ v.next.1
  refine B.compose v.mem v.base.mem ⟨A,am,⟨fun _ q => (mem_sep.mp q).1,?_⟩,?_⟩ (limit D dm sep)
  · intro i u
    have m := B.transitive v.mem u
    have d : PastRows M X Z i ∈ I := by
      refine mem_sep.mpr ⟨(w.2 _).mpr ⟨B.past xm zm m,fun _ t => (mem_sep.mp t).1⟩,
        _,B.transitive xm a,a,?_⟩
      intro y _ t g
      obtain ⟨k,j,jm,p,q⟩ := mem_sep.mp t
      exact no ⟨_,mem_sep.mpr ⟨k,j,jm,o.1 _ u _ p,q⟩,g⟩
    obtain ⟨y,g,_⟩ := f.2 _ d
    have e := (pair_mem_prod.mp (f.1 g)).2
    have p := (z i u y e).mpr g
    refine ⟨_,rel_mem.mpr ⟨u,mem_sep.mpr ⟨e,i,m,u,p⟩,p⟩,?_⟩
    intro y' t
    obtain ⟨_,e',p'⟩ := rel_mem.mp t
    exact func_single f ((z _ u _ (sub e')).mp p') g
  intro i j y k l
  obtain ⟨u,m,p⟩ := rel_mem.mp k
  obtain ⟨t,_,q⟩ := rel_mem.mp l
  have e := sub m
  rcases o.2.2 _ u _ t with s | s | s
  · exact (apart t e e s q p (refl _ e)).elim
  · exact s
  exact (apart u e e s p q (refl _ e)).elim

end IU1634.Internal
