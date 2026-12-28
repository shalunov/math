import RelayAttemptBranchCopyNative
import RelayBranchCopyWFNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

/-- Embeddings for actual equality and membership only.  This is the
sufficient notion for the well-founded direct-limit readback. -/
structure ActualMembershipBranchCopy (M : ZFCModel.{0}) (L J Q C B : M.obj) : Prop where
  maps : M.Map B M.omega C
  stage : ∀ i, M.mem i M.omega → AttemptAtomic M (M.app B i) (M.app L i) Q
  commute : ∀ i k f x, M.mem i M.omega → M.mem k M.omega →
    StageLE M i k → StageArrow M J i k f → M.mem x (M.app L i) →
    M.app (M.app B k) (M.app f x) = M.app (M.app B i) x

theorem membership_branch_copy_limit_test {L J Q C B i k x y : M.obj} {b : Bool}
    (copy : ActualMembershipBranchCopy M L J Q C B) (d : ActualElementaryDiagram M L J)
    (iw : M.mem i M.omega) (kw : M.mem k M.omega)
    (xi : M.mem x (M.app L i)) (yk : M.mem y (M.app L k)) :
    LimitEvent M L J b i x k y ↔
      LimitTest M b (M.app (M.app B i) x) (M.app (M.app B k) y) := by
  obtain ⟨m,mw,im,km⟩ := stages_have_join iw kw
  obtain ⟨a,aa⟩ := d.arrow _ _ iw mw im
  obtain ⟨z,zz⟩ := d.arrow _ _ kw mw km
  have ae := d.admissible _ _ _ iw mw im aa
  have ze := d.admissible _ _ _ kw mw km zz
  have ax := (ae.1.2 _ xi).1
  have zy := (ze.1.2 _ yk).1
  have e := copy.stage _ mw
  have c1 := copy.commute _ _ _ _ iw mw im aa xi
  have c2 := copy.commute _ _ _ _ kw mw km zz yk
  rw [← c1, ← c2]
  refine (limit_event_at_arbitrary_receiver d iw kw mw im km xi yk).trans
    ((event_at_given_stage d iw kw mw im km aa zz xi yk).trans ?_)
  have h := e.2 _ _ _ _ (e.1.map.2 _ ax).2 (e.1.map.2 _ zy).2
  cases b
  · exact h.2
  · exact h.1

theorem membership_branch_copy_mount {L J Q C B P U f μ : M.obj}
    (copy : ActualMembershipBranchCopy M L J Q C B) (d : ActualElementaryDiagram M L J)
    (raw : ∀ p, M.mem p P ↔ RawStagePoint M L p)
    (fm : M.Map f P U) (onto : M.Onto f P U)
    (eq : ∀ i k x y, M.mem i M.omega → M.mem k M.omega →
      M.mem x (M.app L i) → M.mem y (M.app L k) →
      (M.app f (M.ordered i x) = M.app f (M.ordered k y) ↔ LimitEvent M L J true i x k y))
    (mem : ∀ i k x y, M.mem i M.omega → M.mem k M.omega →
      M.mem x (M.app L i) → M.mem y (M.app L k) →
      (M.atPair μ (M.app f (M.ordered i x)) (M.app f (M.ordered k y)) ↔ LimitEvent M L J false i x k y)) :
    ∃ E, M.Map E U Q ∧ M.InjOn E U ∧
      (∀ i x, M.mem i M.omega → M.mem x (M.app L i) →
        M.app E (M.app f (M.ordered i x)) = M.app (M.app B i) x) ∧
      ∀ u v, M.mem u U → M.mem v U →
        (M.atPair μ u v ↔ M.mem (M.app E u) (M.app E v)) := by
  obtain ⟨E,er⟩ := M.relate U Q (push P (push f (M.env B)))
    (fun q => ∃ p i x z, M.mem p (q 2) ∧ p = M.ordered i x ∧
      M.atPair (q 3) p (q 0) ∧ M.atPair (q 4) i z ∧ M.atPair z x (q 1)) (by sets16410)
  change M.Rel U Q E (fun u y => ∃ p i x z, M.mem p P ∧ p = M.ordered i x ∧
    M.atPair f p u ∧ M.atPair B i z ∧ M.atPair z x y) at er
  have calcY i x u y (iw : M.mem i M.omega) (xi : M.mem x (M.app L i))
      (e : M.app f (M.ordered i x) = u)
      (w : ∃ p k v z, M.mem p P ∧ p = M.ordered k v ∧
        M.atPair f p u ∧ M.atPair B k z ∧ M.atPair z v y) :
      y = M.app (M.app B i) x := by
    obtain ⟨p,k,v,z,pp,px,pu,bz,zy⟩ := w
    obtain ⟨k',v',kw,vk,pr⟩ := (raw _).mp pp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (pr.symm.trans px)
    have t := (map_at fm pu).trans e.symm
    rw [px] at t
    have hit := (membership_branch_copy_limit_test copy d kw iw vk xi).mp ((eq _ _ _ _ kw iw vk xi).mp t)
    rw [← map_at copy.maps bz] at zy
    exact (map_at (copy.stage _ kw).1.map zy).symm.trans hit
  obtain ⟨em,es⟩ := er.map (by
    intro u uu
    obtain ⟨p,pp,pu⟩ := onto _ uu
    obtain ⟨i,x,iw,xi,px⟩ := (raw _).mp pp
    have st := copy.stage _ iw
    refine ⟨_,(st.1.map.2 _ xi).1,⟨p,i,x,_,pp,px,pu ▸ (fm.2 _ pp).2,
      (copy.maps.2 _ iw).2,(st.1.map.2 _ xi).2⟩,?_⟩
    intro y _ w
    exact calcY i x u y iw xi (px ▸ pu) w)
  have reads i x (iw : M.mem i M.omega) (xi : M.mem x (M.app L i)) :
      M.app E (M.app f (M.ordered i x)) = M.app (M.app B i) x := by
    have pp := (raw _).mpr ⟨i,x,iw,xi,rfl⟩
    exact calcY i x _ _ iw xi rfl (es _ (fm.2 _ pp).1)
  refine ⟨E,em,?_,reads,?_⟩
  · intro u v uu vv e
    obtain ⟨p,pp,rfl⟩ := onto _ uu
    obtain ⟨z,zz,rfl⟩ := onto _ vv
    obtain ⟨i,x,iw,xi,rfl⟩ := (raw _).mp pp
    obtain ⟨k,y,kw,yk,rfl⟩ := (raw _).mp zz
    rw [reads _ _ iw xi,reads _ _ kw yk] at e
    exact (eq _ _ _ _ iw kw xi yk).mpr ((membership_branch_copy_limit_test copy d iw kw xi yk).mpr e)
  · intro u v uu vv
    obtain ⟨p,pp,rfl⟩ := onto _ uu
    obtain ⟨z,zz,rfl⟩ := onto _ vv
    obtain ⟨i,x,iw,xi,rfl⟩ := (raw _).mp pp
    obtain ⟨k,y,kw,yk,rfl⟩ := (raw _).mp zz
    rw [reads _ _ iw xi,reads _ _ kw yk]
    exact (mem _ _ _ _ iw kw xi yk).trans (membership_branch_copy_limit_test copy d iw kw xi yk)

end IU13B2.Dyadic.InternalTree.Loom
