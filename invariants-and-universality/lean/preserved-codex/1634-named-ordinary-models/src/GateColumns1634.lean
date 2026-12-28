import ProgramChoice1634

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
variable (p : GateFrame M a b Y)

include U in
theorem split_seq (wm : omega ∈ M) (xm : X ∈ M) (ym : Y ∈ M) (fm : F ∈ M)
    (f : IsFunc omega (prod X Y) F) :
    ∃ A ∈ M, ∃ B ∈ M, IsFunc omega X A ∧ IsFunc omega Y B ∧
      ∀ i x y, pair i (pair x y) ∈ F → pair i x ∈ A ∧ pair i y ∈ B := by
  let A := relation omega X (fun i x => ∃ y ∈ Y, ∃ u ∈ M, u = pair x y ∧ pair i u ∈ F)
  let B := relation omega Y (fun i y => ∃ x ∈ X, ∃ u ∈ M, u = pair x y ∧ pair i u ∈ F)
  have a := two fm ym
  have b := two fm xm
  have u := (a.cons xm).cons wm
  have v := (b.cons ym).cons wm
  have am : A ∈ M := relation_mem U wm xm a (by space_def U u)
  have bm : B ∈ M := relation_mem U wm ym b (by space_def U v)
  have m (i x y) (t : pair i (pair x y) ∈ F) : pair i x ∈ A ∧ pair i y ∈ B := by
    obtain ⟨l,r⟩ := pair_mem_prod.mp (f.1 t)
    have d := U.down (U.prod xm ym) r
    obtain ⟨j,k⟩ := pair_mem_prod.mp r
    exact ⟨rel_mem.mpr ⟨l,j,_,k,_,d,rfl,t⟩,rel_mem.mpr ⟨l,k,_,j,_,d,rfl,t⟩⟩
  refine ⟨_,am,_,bm,⟨fun _ t => (mem_sep.mp t).1,?_⟩,⟨fun _ t => (mem_sep.mp t).1,?_⟩,m⟩
  · intro i n
    obtain ⟨q,k,_⟩ := f.2 i n
    obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (f.1 k)).2
    refine ⟨_,(m _ _ _ k).1,fun _ l => ?_⟩
    obtain ⟨_,_,_,_,_,_,rfl,t⟩ := rel_mem.mp l
    exact (pair_inj.mp (func_single f t k)).1
  intro i n
  obtain ⟨q,k,_⟩ := f.2 i n
  obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (f.1 k)).2
  refine ⟨_,(m _ _ _ k).2,fun _ l => ?_⟩
  obtain ⟨_,_,_,_,_,_,rfl,t⟩ := rel_mem.mp l
  exact (pair_inj.mp (func_single f t k)).2

structure GateRows (p : GateFrame M a b Y) (Z S I J K H : ZFSet.{u}) : Prop where
  mi : I ∈ M
  mj : J ∈ M
  mkMem : K ∈ M
  mh : H ∈ M
  seq : IsFunc omega Z S
  fi : IsFunc omega p.V I
  fj : IsFunc omega p.V J
  fk : IsFunc omega p.V K
  fh : IsFunc omega p.T H
  rows : ∀ i ∈ omega, ∃ W L R F A,
    pair i W ∈ I ∧ pair i L ∈ J ∧ pair i R ∈ K ∧ pair i F ∈ H ∧ pair i A ∈ S ∧
    Graded a F W ∧ Evaluates Y W L R A

include U in
theorem Batch.extract {p : GateFrame M a b Y} (h : Batch p Z S E) :
    ∃ I J K H, GateRows p Z S I J K H := by
  have v := p.mat.1
  have t := p.ranks.1
  obtain ⟨I,a,X,m,f,g,u⟩ := split_seq U p.wm v (U.prod v (U.prod v t)) h.mem h.assignments
  obtain ⟨J,b,Y,n,k,l,w⟩ := split_seq U p.wm v (U.prod v t) m g
  obtain ⟨K,c,H,d,x,y,z⟩ := split_seq U p.wm v t n l
  refine ⟨_,_,_,_,a,b,c,d,h.seq,f,k,x,y,?_⟩
  intro i j
  obtain ⟨W,_,L,_,R,_,F,_,⟨_,_,r,o⟩,s,A,_,a',b'⟩ := h.codes _ j
  obtain rfl := o.eq
  obtain ⟨q,e⟩ := u _ _ _ r
  obtain ⟨q',e'⟩ := w _ _ _ e
  exact ⟨_,_,_,_,_,q,q',(z _ _ _ e').1,(z _ _ _ e').2,a',s,b'⟩

end IU1634.Internal
