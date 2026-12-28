import IU13BNativeSynchronizedTree

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

def PackedCodedNext (M : ZFCModel.{0}) (p q : M.obj) :=
  ∃ n l r z a x g m L R Z A X G, p = PackNode M n l r z a x g ∧
    q = PackNode M m L R Z A X G ∧ m = M.succ n ∧
    BitsAt M L n l ∧ BitsAt M R n r ∧ BitsAt M Z n z ∧ BitsAt M A n a ∧
    BitsAt M X n x ∧ M.sub g G

theorem packed_coded_next_iff (p q : PackedTrack M) :
    PackedCodedNext M p.code q.code ↔ p.next q := by
  constructor
  · rintro ⟨n,l,r,z,a,x,g,m,L,R,Z,A,X,G,p',q',h⟩
    have pp : p = (⟨n,l,r,z,a,x,g⟩ : PackedTrack M) := PackedTrack.code_inj p'
    have qq : q = (⟨m,L,R,Z,A,X,G⟩ : PackedTrack M) := PackedTrack.code_inj q'
    exact pp.symm ▸ qq.symm ▸ h
  · intro h
    exact ⟨p.n,p.l,p.r,p.z,p.a,p.x,p.g,q.n,q.l,q.r,q.z,q.a,q.x,q.g,rfl,rfl,h⟩

theorem packed_coded_next_definable (M : ZFCModel.{0}) (s t : Nat) :
    M.D (fun i => PackedCodedNext M (i s) (i t)) := by
  unfold PackedCodedNext BitsAt
  repeat first | apply pack_node_definable | apply D.some | apply D.both
  all_goals sets16410

/-- The relation edge is oriented as descent from a shorter to a
longer node, and extends all tracks on both sides exactly one level. -/
def SynchronizedNext (M : ZFCModel.{0}) (long short : M.obj) :=
  ∃ a b c d, short = M.ordered a b ∧ long = M.ordered c d ∧
    PackedCodedNext M a c ∧ PackedCodedNext M b d

theorem actual_synchronized_next (M : ZFCModel.{0}) (H : M.obj) :
    ∃ J, M.Rel H H J (SynchronizedNext M) := by
  exact M.relate H H (M.env H) (fun s => SynchronizedNext M (s 0) (s 1))
    (by unfold SynchronizedNext
        apply D.some; apply D.some; apply D.some; apply D.some
        apply D.both
        · sets16410
        apply D.both
        · sets16410
        exact D.both (packed_coded_next_definable M 3 1) (packed_coded_next_definable M 2 0))

theorem synchronized_next_iff (a b c d : PackedTrack M) :
    SynchronizedNext M (M.ordered c.code d.code) (M.ordered a.code b.code) ↔
      a.next c ∧ b.next d := by
  constructor
  · rintro ⟨_,_,_,_,p,q,ac,bd⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) p
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) q
    exact ⟨(packed_coded_next_iff _ _).mp ac,(packed_coded_next_iff _ _).mp bd⟩
  · rintro ⟨ac,bd⟩
    exact ⟨_,_,_,_,rfl,rfl,(packed_coded_next_iff _ _).mpr ac,(packed_coded_next_iff _ _).mpr bd⟩

end IU13B1.NativeProjection

