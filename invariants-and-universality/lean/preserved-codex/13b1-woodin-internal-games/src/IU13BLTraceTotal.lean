import IU13BLTrace

/-! Construct the translated name by Separation on a genuine product.
Only the edges carrying conditions in the presentation are copied. -/
namespace IU13B1.Large.Lift.Relabel
open IU16410 IU16410.ZFCModel IU16410.CohenRealization Emb.Eval
variable {M : ZFCModel.{0}} {C f F a b : M.obj}

theorem parent (m : M.Map f C b) (tr : Trace M C f F)
    (h : ∀ c, Child M C a c → ∃ v, M.atPair F c v) :
    Has M C f a := by
  obtain ⟨u,r⟩ := M.relate (M.sUnion (M.sUnion F)) b
    (push C (push f (push F (M.env a))))
    (fun s => ∃ c p, M.mem p (s 2) ∧ M.atPair (s 5) c p ∧
      M.atPair (s 3) p (s 1) ∧ M.atPair (s 4) c (s 0)) (by int16410)
  change M.Rel (M.sUnion (M.sUnion F)) b u (fun v q =>
    ∃ c p, M.mem p C ∧ M.atPair a c p ∧ M.atPair f p q ∧ M.atPair F c v) at r
  let G := M.adjoin F (M.ordered a u)
  have up {x y} (t : M.atPair F x y) : M.atPair G x y :=
    (M.adjoin_iff _ _ _).mpr (.inl t)
  refine ⟨G,?_,u,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  intro x y e
  rcases (M.adjoin_iff _ _ _).mp e with old|top
  · constructor
    · intro c p hp k
      obtain ⟨v,q,z,t,l⟩ := (tr x y old).1 c p hp k
      exact ⟨v,q,up z,t,l⟩
    · intro v q k
      obtain ⟨c,p,hp,z,t,l⟩ := (tr x y old).2 v q k
      exact ⟨c,p,hp,z,t,up l⟩
  · obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) top
    constructor
    · intro c p hp k
      obtain ⟨v,z⟩ := h c ⟨p,hp,k⟩
      obtain ⟨mq,t⟩ := m.2 p hp
      exact ⟨v,_,up z,t,(r.2 _ _ (second z) mq).mpr ⟨c,p,hp,k,t,z⟩⟩
    · intro v q k
      obtain ⟨i,j,mi,mj,l⟩ := r.1 _ k
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) l
      obtain ⟨c,p,hp,z,t,g⟩ := (r.2 _ _ mi mj).mp k
      exact ⟨c,p,hp,z,t,up g⟩

theorem total (m : M.Map f C b) (a : M.obj) : Has M C f a := by
  obtain ⟨D,t,ha⟩ := ground_transitive_cover M a
  obtain ⟨F,tr,hit⟩ := collect M C f D
  obtain ⟨B,d⟩ := M.cut D (push C (M.env f)) _ (dHas M 1 2 0).neg
  change ∀ x, M.mem x B ↔ M.mem x D ∧ ¬Has M C f x at d
  apply Classical.byContradiction
  intro no
  obtain ⟨x,mx,low⟩ := minimal_child t (fun _ p => ((d _).mp p).1) ((d _).mpr ⟨ha,no⟩) C
  obtain ⟨xd,bad⟩ := (d x).mp mx
  apply bad
  apply parent m tr
  intro c child
  have cd := child.inside t xd
  exact hit c cd (Classical.byContradiction fun n => low c child ((d _).mpr ⟨cd,n⟩))

end IU13B1.Large.Lift.Relabel
