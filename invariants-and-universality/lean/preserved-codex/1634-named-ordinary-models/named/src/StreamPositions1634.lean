import CohenGuestCodes1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {I K S H F Y J : ZFSet.{u}} (U : Space M)

def StreamAt (K H i s : ZFSet.{u}) :=
  ∀ n ∈ omega, ∀ a ∈ K, pair n a ∈ s ↔ pair (pair i n) a ∈ H

def Retrieve (K S F J : ZFSet.{u}) :=
  relation K K (fun z y => ∃ s ∈ S, pair s z ∈ F ∧
    ∃ n ∈ omega, ∃ a ∈ K, pair n a ∈ s ∧ pair a y ∈ J)

include U in
theorem retrieve_mem (km : K ∈ M) (wm : omega ∈ M)
    (sm : S ∈ M) (fm : F ∈ M) (jm : J ∈ M) : Retrieve K S F J ∈ M := by
  have p := ((two fm jm).cons sm).cons wm
  have t := (p.cons km).cons km
  exact relation_mem U km km p (by space_def U t)

include U in
theorem stream_position (km : K ∈ M) (wm : omega ∈ M)
    (s : Sequences M omega K S) (hm : H ∈ M) (f : IsFunc (prod I omega) K H)
    {i} (im : i ∈ M) (b : i ∈ I) : ∃! z, z ∈ S ∧ StreamAt K H i z := by
  let z := relation omega K (fun n a => pair (pair i n) a ∈ H)
  have p := two im hm
  have t := (p.cons km).cons wm
  have zm : z ∈ M := relation_mem U wm km p (by space_def U t)
  have part : IsFunc omega K z := by
    refine ⟨fun _ a => (mem_sep.mp a).1,?_⟩
    intro n nw
    obtain ⟨a,m,_⟩ := f.2 _ (pair_mem_prod.mpr ⟨b,nw⟩)
    exact ⟨a,rel_mem.mpr ⟨nw,(pair_mem_prod.mp (f.1 m)).2,m⟩,
      fun _ l => func_single f (rel_mem.mp l).2.2 m⟩
  refine ⟨z,⟨(s.2 _).mpr ⟨zm,part⟩,fun n j a k =>
    ⟨fun l => (rel_mem.mp l).2.2,fun l => rel_mem.mpr ⟨j,k,l⟩⟩⟩,?_⟩
  rintro z' ⟨m,e⟩
  apply ZFSet.ext
  intro w
  constructor
  · intro a
    obtain ⟨n,j,x,k,rfl⟩ := mem_prod.mp (((s.2 _).mp m).2.1 a)
    exact rel_mem.mpr ⟨j,k,(e n j x k).mp a⟩
  intro a
  obtain ⟨n,j,x,k,rfl⟩ := mem_prod.mp (part.1 a)
  exact (e n j x k).mpr (rel_mem.mp a).2.2

include U in
theorem StreamTable.collapse {test : ZFSet.{u} → ZFSet.{u} → Prop}
    (h : StreamTable I K Y H test) (im : I ∈ M) (km : K ∈ M) (wm : omega ∈ M)
    (s : Sequences M omega K S) (hm : H ∈ M) (fm : F ∈ M) (index : Injects S K F)
    (r : ∀ a ∈ K, ∀ y ∈ K, pair a y ∈ J ↔ test a y) :
    ∃ C ∈ M, IsFunc I K C ∧ ∀ i ∈ I, ∀ z, pair i z ∈ C →
      ∀ y ∈ K, pair z y ∈ Retrieve K S F J ↔ pair i y ∈ Y := by
  let C := relation I K (fun i z => ∃ t ∈ S, pair t z ∈ F ∧ StreamAt K H i t)
  have p := ((two fm hm).cons s.1).cons wm
  have t := (p.cons km).cons im
  have m : C ∈ M := relation_mem U im km p (by unfold StreamAt; space_def U t)
  refine ⟨_,m,⟨fun _ a => (mem_sep.mp a).1,?_⟩,?_⟩
  · intro i b
    obtain ⟨a,⟨l,d⟩,e⟩ := stream_position U km wm s hm h.1 (U.down im b) b
    obtain ⟨z,k,_⟩ := index.1.2 a l
    refine ⟨z,rel_mem.mpr ⟨b,(pair_mem_prod.mp (index.1.1 k)).2,a,l,k,d⟩,?_⟩
    intro z' k'
    obtain ⟨_,_,a',l',u,g⟩ := rel_mem.mp k'
    exact func_single index.1 (e a' ⟨l',g⟩ ▸ u) k
  intro i b z q y l
  obtain ⟨_,zk,a,x,v,d⟩ := rel_mem.mp q
  rw [h.2 i b y]
  constructor
  · intro o
    obtain ⟨_,_,a',_,v',n,j,u,k,e,f⟩ := rel_mem.mp o
    exact ⟨n,j,u,k,(d n j u k).mp (index.2 _ _ _ v' v ▸ e),(r _ k _ l).mp f⟩
  rintro ⟨n,j,u,k,e,f⟩
  exact rel_mem.mpr ⟨zk,l,a,x,v,n,j,u,k,(d n j u k).mpr e,(r _ k _ l).mpr f⟩

end IU1634.Internal
