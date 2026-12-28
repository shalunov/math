import IU13BCodeKits

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem gather (s : M.AtMost D M.omega)
    (g : ∀ U, M.mem U D → Good M M.omega X U) :
    ∃ H, Kit M M.omega H ∧ ∀ U, M.mem U D → Ticket M M.omega X U H := by
  by_cases z : ∃ U, M.mem U D
  · let P : GroundRelation M := fun w => Ticket M (w 0) (w 1)
    have d : InternallyCodedRelation M P := fun ι i j => dTicket M (ι 0) (ι 1) i j
    obtain ⟨Y,y⟩ := ground_internal_witness_bound (ground_transitive_cover M) d
      (push M.omega (M.env X)) D
    obtain ⟨R,r⟩ := M.relate D Y (push M.omega (M.env X))
      (fun w => Ticket M (w 2) (w 3) (w 0) (w 1)) (by apply dTicket)
    change M.Rel D Y R (Ticket M M.omega X) at r
    obtain ⟨f,m,k⟩ := select r (fun _ h => y _ h (g _ h))
    obtain ⟨L,l⟩ := M.relate D (M.sUnion Y) (M.env f)
      (fun w => ∃ T, M.atPair (w 2) (w 0) T ∧ M.mem (w 1) T) (by int16410)
    change M.Rel D (M.sUnion Y) L (fun U a => ∃ T, M.atPair f U T ∧ M.mem a T) at l
    obtain ⟨H,c,u⟩ := small_union l s (fun i b Z v =>
      ZFCModel.trans (sub_bound (b := M.app f i) fun x a => by
        obtain ⟨_,_,t,w⟩ := (v _).mp a
        exact (map_at m t).symm ▸ w) (k i b).1.2.1)
    have sub (U) (h : M.mem U D) : M.sub (M.app f U) H :=
      fun _ a => (u _).mpr ⟨(M.laws.union_spec _ _).mpr ⟨_,(m.2 _ h).1,a⟩,U,h,_,(m.2 _ h).2,a⟩
    obtain ⟨U,h⟩ := z
    have t : Kit M M.omega H := by
      refine ⟨?_,c,sub _ h _ (k _ h).1.2.2⟩
      intro a i b j
      obtain ⟨_,V,w,T,v,r⟩ := (u _).mp i
      exact sub _ w _ ((k _ w).1.1 _ ((map_at m v).symm ▸ r) _ j)
    refine ⟨H,t,?_⟩
    intro V w
    obtain ⟨_,a,p,q,r⟩ := k _ w
    exact ⟨t,a,sub _ w _ p,q,r⟩
  obtain ⟨H,t⟩ := first_kit M
  exact ⟨H,t,fun _ a => (z ⟨_,a⟩).elim⟩

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
