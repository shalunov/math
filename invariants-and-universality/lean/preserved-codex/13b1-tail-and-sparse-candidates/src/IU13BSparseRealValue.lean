import IU13BSparseRealRule

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective.Candidate
variable (L : Presentation P) {yes : Bool} {θ : Formula}

theorem screen_value (h : Local M C E D G) (w : Visible ι I G)
    (a : Screen M C E D b) : real N (interpret N I (ι.j b)) := by
  obtain ⟨o,u,hm,c,d⟩ := a
  apply (N.laws.power_spec _ _).mpr
  intro z hz
  obtain ⟨x,⟨p,k,v⟩,rfl⟩ := (visible_members w _ _).mp hz
  obtain ⟨q,n,t⟩ := h.hit k (d _ _ v (h.valid _ k))
  have y := yes_value h w n t
  rw [label w k (h.valid _ k) c] at y
  obtain ⟨l,j,e⟩ := (ι.members _ _).mp y
  rw [← e,← ι.natural]
  exact (ι.mem _ _).mpr (thin hm l j)

theorem screen [Countable M.obj] (a : ∀ {G}, ∀ g : Generic P G, real (extension L g) (g.name b)) :
    Screen M L.carrier L.edges (M.power L.carrier) b := by
  obtain ⟨u,c⟩ := labels_total M L.carrier M.omega
  refine ⟨_,_,M.pred,c,?_⟩
  intro x p h hp
  apply demand (ordered L)
  · obtain ⟨φ,z,_⟩ := upAffirms M 1 2 0 3 4
    exact ⟨φ,push L.edges (push (M.power L.carrier) (push x (M.env u))),
      fun i => (z (push i (push L.edges (push (M.power L.carrier) (push x (M.env u)))))).symm⟩
  intro q eq
  have l := (L.edge _ _).mp eq
  obtain ⟨G,g,m⟩ := generate P l.1
  have k := g.weaker _ m _ l
  have e : g.mem (g.name x) (g.name b) := (g.members _ _).mpr ⟨x,p,k,h,rfl⟩
  have f := ((extension L g).laws.power_spec _ _).mp (a g) (g.name x) e
  rw [← (Cross.checkInclusion L g).natural] at f
  have i : g.mem (g.name x) (g.name u) := by
    rw [← check_eq L g c]
    exact f
  obtain ⟨r,n,w⟩ := (holds_mem L g x u).mp i
  obtain ⟨t,_,v,z⟩ := g.directed _ m _ n
  exact ⟨t,(L.edge _ _).mpr v,(mirrors (ordered L)).mpr (lower_mem L w z)⟩

end IU13B1.Sparse
