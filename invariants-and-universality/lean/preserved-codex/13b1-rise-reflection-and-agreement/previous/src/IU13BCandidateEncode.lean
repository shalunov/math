import IU13BCandidateSound

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

def Mark (M : ZFCModel.{0}) (t s g u v f x y a i j : M.obj) :=
  (a = t ∧ ∃ b c, M.atPair f i b ∧ M.atPair f j c ∧ M.mem b c) ∨
  (a = s ∧ M.atPair f j i) ∨
  (a = g ∧ ((i = u ∧ M.mem j x) ∨ (i = v ∧ M.mem j y)))

theorem encode (p : Pairing M h) (t s g u v f x y : M.obj) :
    ∃ r, real M r ∧ ∀ a i j, M.mem a M.omega → M.mem i M.omega → M.mem j M.omega →
      (Bit M h a r i j ↔ Mark M t s g u v f x y a i j) := by
  obtain ⟨r,l⟩ := M.cut M.omega
    (push h (push t (push s (push g (push u (push v (push f (push x (M.env y)))))))))
    (fun z => ∃ a i j, Slot M (z 1) a i j (z 0) ∧
      Mark M (z 2) (z 3) (z 4) (z 5) (z 6) (z 7) (z 8) (z 9) a i j)
    (by unfold Slot Mark; int16410)
  change ∀ z, M.mem z r ↔ M.mem z M.omega ∧ ∃ a i j, Slot M h a i j z ∧ Mark M t s g u v f x y a i j at l
  refine ⟨r,(M.laws.power_spec _ _).mpr fun _ q => ((l _).mp q).1,?_⟩
  intro a i j ha hi hj
  obtain ⟨z,hz,q⟩ := slot_total p ha hi hj
  rw [read p q,l,and_iff_right hz]
  constructor
  · rintro ⟨b,i',j',w,m⟩
    obtain ⟨rfl,rfl,rfl⟩ := slot_inj p q w
    exact m
  exact fun k => ⟨a,i,j,q,k⟩

structure Tags (M : ZFCModel.{0}) (t s g u v : M.obj) : Prop where
  rel : M.mem t M.omega
  nat : M.mem s M.omega
  arg : M.mem g M.omega
  fst : M.mem u M.omega
  snd : M.mem v M.omega
  rn : t ≠ s
  ra : t ≠ g
  na : s ≠ g
  xy : u ≠ v

theorem tags (M : ZFCModel.{0}) : Tags M M.empty M.one (M.succ M.one) M.empty M.one := by
  have z := M.laws.infinity.1.1
  have i := M.laws.infinity.1.2 _ z
  have j := M.laws.infinity.1.2 _ i
  exact ⟨z,i,j,z,i,Ne.symm (M.succ_ne _),Ne.symm (M.succ_ne _),
    fun e => M.succ_ne M.empty (M.succ_inj z i e).symm,Ne.symm (M.succ_ne _)⟩

structure Writes (M : ZFCModel.{0}) (h t s g u v r f x y : M.obj) : Prop where
  rel : ∀ i j, M.mem i M.omega → M.mem j M.omega →
    (Bit M h t r i j ↔ M.mem (M.app f i) (M.app f j))
  nat : ∀ n i, M.mem n M.omega → M.mem i M.omega → (Bit M h s r n i ↔ M.app f i = n)
  args : ∀ n, M.mem n M.omega → Arguments M h g u v r x y n

theorem writes (p : Pairing M h) (z : Tags M t s g u v) (m : M.Map f M.omega T)
    (x y : M.obj) : ∃ r, real M r ∧ Writes M h t s g u v r f x y := by
  obtain ⟨r,hr,k⟩ := encode p t s g u v f x y
  refine ⟨r,hr,?_,?_,?_⟩
  · intro i j hi hj
    rw [k _ _ _ z.rel hi hj]
    unfold Mark
    rw [and_iff_right rfl,iff_false_intro z.rn,iff_false_intro z.ra,false_and,false_and,or_false,or_false]
    constructor
    · rintro ⟨b,c,w,l,e⟩
      rwa [map_at m w,map_at m l]
    exact fun e => ⟨_,_,(m.2 _ hi).2,(m.2 _ hj).2,e⟩
  · intro n i hn hi
    rw [k _ _ _ z.nat hn hi]
    unfold Mark
    rw [iff_false_intro z.rn.symm,iff_false_intro z.na,false_and,false_and,false_or,or_false,
      and_iff_right rfl]
    exact ⟨map_at m,fun e => e ▸ (m.2 _ hi).2⟩
  intro n hn
  unfold Arguments
  rw [k _ _ _ z.arg z.fst hn,k _ _ _ z.arg z.snd hn]
  simp only [Mark,z.ra.symm,z.na.symm,z.xy,z.xy.symm,false_and,false_or,or_false,
    true_and,iff_self,and_self]

end IU13B.ModelBT.Wadge.Projective.Candidate
