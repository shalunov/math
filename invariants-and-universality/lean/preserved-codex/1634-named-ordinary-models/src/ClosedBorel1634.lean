import CylinderFamily1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable {N Y Z A F T n D : ZFSet.{u}} (B : Ground M l) (U : Space N) (inc : M ⊆ N)
    (ym : Y ∈ N)

include B U inc ym in
theorem closed_borel (am : A ∈ N) (s : A ⊆ prod Y Y) (a : ClosedSquare Y A) :
    SquareBorelSet N Y A := by
  obtain ⟨C,F,fm,f⟩ := patch_catalog B
  obtain ⟨T,tm,k⟩ := patch_matrix B U inc ym
  refine ⟨am,s,?_⟩
  intro Z zm h
  let S := PatchFamily Y Z (cyls M) F T A
  have sm : S ∈ N := patch_family_mem U ym (inc B.nat) zm (inc C) (inc fm) tm am
  have g : IsFunc omega Z S := by
    refine ⟨fun _ m => by unfold S PatchFamily relation at m; exact (mem_sep.mp m).1,?_⟩
    intro i j
    obtain ⟨L,l,r⟩ := patch_fiber (A := A) B U inc zm h f k j
    refine ⟨L,rel_mem.mpr ⟨j,l,r⟩,?_⟩
    intro V v
    obtain ⟨_,b,w⟩ := rel_mem.mp v
    exact ZFSet.ext fun z =>
      ⟨fun e => (r z (h.sets V b e)).mpr ((w z (h.sets V b e)).mp e),
       fun e => (w z (h.sets L l e)).mpr ((r z (h.sets L l e)).mp e)⟩
  have e : squareCompl Y A = countableJoin Y Z S := by
    refine square_ext (Y := Y) (A := squareCompl Y A) (B := countableJoin Y Z S)
      (fun _ v => (mem_sep.mp v).1) (fun _ v => (mem_sep.mp v).1) ?_
    intro x i y j
    have t := pair_mem_prod.mpr ⟨i,j⟩
    rw [square_compl i j,countableJoin,mem_sep,and_iff_right t]
    constructor
    · intro n
      obtain ⟨c,u,v,d⟩ := avoid_closed B a ⟨x,i⟩ ⟨y,j⟩ n
      obtain ⟨m,p,_⟩ := f.1.2 _ u
      have q := (pair_mem_prod.mp (f.1.1 p)).2
      obtain ⟨L,r,_⟩ := g.2 _ q
      refine ⟨_,q,_,(pair_mem_prod.mp (g.1 r)).2,r,((rel_mem.mp r).2.2 _ t).mpr
        ⟨_,u,p,(k _ u _).mpr (rel_mem.mpr ⟨i,j,v⟩),?_⟩⟩
      intro z l b
      obtain ⟨x',i',y',j',rfl⟩ := mem_prod.mp (s l)
      exact d _ i' _ j' (rel_mem.mp ((k _ u _).mp b)).2.2 l
    rintro ⟨_,_,_,_,m,l⟩ v
    obtain ⟨_,_,_,d,p⟩ := ((rel_mem.mp m).2.2 _ t).mp l
    exact p _ v d
  have r := h.join _ sm g
  rw [← e] at r
  exact square_double s ▸ h.compl _ r

include B U inc ym in
theorem fsigma_borel (dm : D ∈ N) (d : IsFunc (prod Y Y) Y D) (s : InternalFSigma N Y D) :
    BorelDecoder N Y D := by
  obtain ⟨V,q,h⟩ := s
  refine ⟨dm,d,?_⟩
  intro n i
  let E := relation Y Y (fun x y => ∃ t ∈ Y, pair (pair x y) t ∈ D ∧ n ∈ t)
  have v := (two dm ym).cons (U.down (inc B.nat) i)
  have w := (v.cons ym).cons ym
  have em : E ∈ N := relation_mem U ym ym v (by space_def U w)
  have es : E ⊆ prod Y Y := fun _ t => (mem_sep.mp t).1
  refine ⟨em,es,?_⟩
  intro Z zm l
  obtain ⟨S,m,f,r,a⟩ := h _ i
  have g : IsFunc omega Z S := by
    refine ⟨?_,f.2⟩
    intro t b
    obtain ⟨j,k,A,p,rfl⟩ := mem_prod.mp (f.1 b)
    obtain ⟨x,y⟩ := (q.2 A).mp p
    exact pair_mem_prod.mpr ⟨k,(closed_borel B U inc ym x y (r _ _ b)).2.2 _ zm l⟩
  have z := l.join _ m g
  change E ∈ Z
  suffices e : E = countableJoin Y Z S from e.symm ▸ z
  refine square_ext es (l.sets _ z) ?_
  intro x j y k
  have p := pair_mem_prod.mpr ⟨j,k⟩
  unfold E
  rw [rel_mem,and_iff_right j,and_iff_right k,countableJoin,mem_sep,
    and_iff_right p]
  constructor
  · rintro ⟨t,_,b,e⟩
    obtain ⟨u,c,A,_,d,e⟩ := (a _ j _ k _ b).mp e
    exact ⟨_,c,_,(pair_mem_prod.mp (g.1 d)).2,d,e⟩
  rintro ⟨u,c,A,_,b,e⟩
  obtain ⟨t,l,_⟩ := d.2 _ p
  exact ⟨_,(pair_mem_prod.mp (d.1 l)).2,l,(a _ j _ k _ l).mpr
    ⟨_,c,_,(pair_mem_prod.mp (f.1 b)).2,b,e⟩⟩

end IU1634.Internal
