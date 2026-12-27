import CrossStageDense
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.Cross
variable {M V : ZFCModel.{0}}

variable {P L T D Q R a p q x y b t u : M.obj} {G : Set M.obj}

namespace Stage
variable (s : Stage M P L T D Q R a) (g : Generic (internalOrder s.it.orderOn) G)
    (A : Stock (s.world g)) (tab : DyadicTables T D a s.site (s.before g) A)

include s g tab
theorem active_meets (B : Presentation (tripleOrder A)) {U : (s.world g).obj}
    (d : DenseOn (s.world g) B.carrier B.edges U) :
    ∃ x, (s.world g).mem x U ∧ x ∈ s.active g A := by
  let h := s.before g
  obtain ⟨τ,rfl⟩ := as_name h U
  obtain ⟨E,e⟩ := M.cut R (push Q (push L (push a (push s.site.edges (M.env τ)))))
    (fun u => ∃ y v, M.mem y (u 1) ∧ M.atPair (u 2) (u 0) y ∧ M.atPair (u 0) (u 3) v ∧
      Belongs M (u 4) y v (u 5))
    (by
      apply IU16410.ZFCModel.D.some
      apply IU16410.ZFCModel.D.some
      exact (IU16410.ZFCModel.D.atom M 1 3).both ((IU16410.ZFCModel.D.atPair M 4 2 1).both
        ((IU16410.ZFCModel.D.atPair M 2 5 0).both (dBelongs M 6 1 0 7))))
  change ∀ q, M.mem q E ↔ M.mem q R ∧ ∃ y v, M.mem y Q ∧ M.atPair L q y ∧
    M.atPair q a v ∧ Belongs M s.site.edges y v τ at e
  obtain ⟨p,hp,dec⟩ := (s.after g).ground E
  rcases dec with mem|no
  · obtain ⟨y,v,hy,j,b,m⟩ := ((e _).mp mem).2
    have gy : y ∈ segment M G Q :=
      ⟨((meeting_iff _).mp g).weak _ _ hp.1 ((s.left _).mp hy).1 j,hy⟩
    exact ⟨h.name v,(satisfaction s.site h (.mem 0 1) (push v (M.env τ))).mpr ⟨y,gy,m⟩,
      s.active_name g A tab hp b⟩
  · obtain ⟨v,perm,w,cmp⟩ := s.find_slot g A tab hp B d
    obtain ⟨z,hz,u⟩ := (h.truth (push v (M.env τ)) (.mem 0 1)).mp w
    obtain ⟨x,pr⟩ := prefix_exists M p a
    obtain ⟨q,y,hq,l,j,hy,yz,t⟩ := s.supply g hp pr hz perm cmp
    have f := IU11121.Forcing.monotone _ _ _ u
      (show IU11121.Forcing.Refines (internalOrder (cut_order s.it.orderOn s.left)) y z from
        ⟨hy.2,hz.2,yz⟩)
    have b := (interpret_iff s.site (.mem 0 1) (push v (M.env τ)) hy.2).mpr f
    have r := (s.it.projections.restrict _ s.here _ _ ((s.right _).mp hq).1 j).2.1
    exact (no q ⟨hq,hp.2,l⟩ ((e q).mpr ⟨hq,y,v,hy.2,r,t,b⟩)).elim

end Stage

end IU13B2.Dyadic.Cross
