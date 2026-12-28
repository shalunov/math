import IU13BCodeUnique
import IU13BSuccessorPull

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


/-- Both evaluations are intrinsic. A discrepancy on one old input
would have a membership-minimal discrepant subcode in the larger world. -/
theorem absolute (e : Inclusion M E) {Y V' : E.obj} (l : M.mem x X) (r : E.mem (e.j x) Y)
    (p : Val M o X a U) (q : Val E (e.j o) Y (e.j a) V') :
    E.mem (e.j x) V' ↔ M.mem x U := by
  obtain ⟨T,t,m⟩ := ground_transitive_cover M a
  obtain ⟨F,_,f⟩ := table t o X
  obtain ⟨S,s,z⟩ := ground_transitive_cover E (e.j T)
  obtain ⟨G,_,g⟩ := table s (e.j o) Y
  obtain ⟨B,d⟩ := E.cut (e.j T) (push (e.j F) (push G (E.env (e.j x))))
    (fun w => ∃ u v, E.atPair (w 1) (w 0) u ∧ E.atPair (w 2) (w 0) v ∧
      ¬(E.mem (w 3) v ↔ E.mem (w 3) u)) (by int16410)
  change ∀ i, E.mem i B ↔ E.mem i (e.j T) ∧ ∃ u v,
    E.atPair (e.j F) i u ∧ E.atPair G i v ∧ ¬(E.mem (e.j x) v ↔ E.mem (e.j x) u) at d
  have hit {b Z} {D : E.obj} (h : M.mem b T) (v : Val M o X b Z)
      (w : Val E (e.j o) Y (e.j b) D) (n : ¬(E.mem (e.j x) D ↔ M.mem x Z)) :
      E.mem (e.j b) B :=
    (d _).mpr ⟨(e.mem _ _).mpr h,_,_,(e.graph _ _ _).mpr ((f _ _).mpr ⟨h,v⟩),
      (g _ _).mpr ⟨s _ z _ ((e.mem _ _).mpr h),w⟩,fun a => n (a.trans (e.mem _ _))⟩
  by_contra bad
  obtain ⟨i,h,min⟩ := E.laws.foundation B (nonempty_set (hit m p q bad))
  obtain ⟨k,u,v,c,j,n⟩ := (d _).mp h
  obtain ⟨b,b₀,rfl⟩ := (e.members _ _).mp k

  obtain ⟨u',_,eq⟩ := (e.members _ _).mp c
  obtain ⟨_,u₀,_,rfl,_⟩ := Rank.Successor.pull_pair (e := e) eq
  have w := ((f _ _).mp ((e.graph _ _ _).mp c)).2
  have y := ((g _ _).mp j).2
  apply n
  refine Iff.trans ?_ (e.mem _ _).symm
  by_cases i : M.mem b o
  · rw [leaf w i l,leaf y ((e.mem _ _).mpr i) r,e.mem]
  rw [node w i l,node y (fun a => i ((e.mem _ _).mp a)) r]
  have ih {k Z} {D : E.obj} (k₀ : M.mem k b) (a : Val M o X k Z)
      (c : Val E (e.j o) Y (e.j k) D) : E.mem (e.j x) D ↔ M.mem x Z :=
    Classical.byContradiction fun h => min _ ((e.mem _ _).mpr k₀) (hit (t _ b₀ _ k₀) a c h)
  apply not_congr
  constructor
  · rintro ⟨i,D,k₀,i₀,h₁,h₂⟩
    obtain ⟨k,k₁,rfl⟩ := (e.members _ _).mp k₀
    obtain ⟨Z,m⟩ := total o X k
    exact ⟨k,Z,k₁,fun eq => i₀ (congrArg e.j eq),m,(ih k₁ m h₁).mp h₂⟩
  rintro ⟨k,Z,k₁,i₀,m,h₂⟩
  obtain ⟨D,h₁⟩ := total (e.j o) Y (e.j k)
  exact ⟨_,D,(e.mem _ _).mpr k₁,fun eq => i₀ (e.inj _ _ eq),h₁,(ih k₁ m h₁).mpr h₂⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
