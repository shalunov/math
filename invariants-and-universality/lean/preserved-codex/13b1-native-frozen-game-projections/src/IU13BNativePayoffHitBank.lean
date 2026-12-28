import IU13BNativePayoffPathScan
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Skipped
variable {V : ZFCModel.{0}}

def NativeNumberedPacket (V : ZFCModel.{0}) (k c n s t p q : V.obj) :=
  ∃ z, Packet V V.omega n s t p q z ∧ V.atPair k z c

theorem native_numbered_packet_unique {k c n s t p q n' s' t' p' q' : V.obj}
    (h : Numbering V k)
    (a : NativeNumberedPacket V k c n s t p q)
    (b : NativeNumberedPacket V k c n' s' t' p' q') :
    n = n' ∧ s = s' ∧ t = t' ∧ p = p' ∧ q = q' := by
  obtain ⟨T,m,i,dom⟩ := h
  obtain ⟨z,g,e⟩ := a
  obtain ⟨w,g',e'⟩ := b
  have eq := i _ _ ((dom _).mpr ⟨_,_,_,_,_,g⟩) ((dom _).mpr ⟨_,_,_,_,_,g'⟩)
    ((map_at m e).trans (map_at m e').symm)
  obtain rfl := eq
  exact packet_unique g g'

def NativePacketLength (V : ZFCModel.{0}) (k c n : V.obj) :=
  ∃ s t p q, NativeNumberedPacket V k c n s t p q

def NativePacketBit (V : ZFCModel.{0}) (k zero c flag i : V.obj) :=
  ∃ n s t p q, NativeNumberedPacket V k c n s t p q ∧
    ((flag = zero ∧ V.mem i s) ∨ (flag ≠ zero ∧ V.mem i t))

def NativePacketEntry (V : ZFCModel.{0}) (k zero c flag i j : V.obj) :=
  ∃ n s t p q, NativeNumberedPacket V k c n s t p q ∧
    ((flag = zero ∧ V.atPair p i j) ∨ (flag ≠ zero ∧ V.atPair q i j))

theorem native_packet_tables (V : ZFCModel.{0}) (k : V.obj) :
    ∃ P W L Bits Entries, V.Product V.omega V.omega P ∧ V.Product V.omega P W ∧
      V.Rel V.omega V.omega L (NativePacketLength V k) ∧
      V.Rel V.omega P Bits (fun c p => ∃ i j, p = V.ordered i j ∧ NativePacketBit V k V.empty c i j) ∧
      V.Rel V.omega W Entries (fun c p => ∃ a i j sub, sub = V.ordered i j ∧
        p = V.ordered a sub ∧ NativePacketEntry V k V.empty c a i j) := by
  obtain ⟨P,hP⟩ := V.cartesian V.omega V.omega
  obtain ⟨W,hW⟩ := V.cartesian V.omega P
  have dN (o k c n s t p q : Nat) :
      V.D (fun a => ∃ z, Packet V (a o) (a n) (a s) (a t) (a p) (a q) z ∧ V.atPair (a k) z (a c)) := by
    apply D.some
    apply D.both
    · exact dPacket V (o+1) (n+1) (s+1) (t+1) (p+1) (q+1) 0
    · sets16410
  obtain ⟨L,l⟩ := V.relate V.omega V.omega (push k (V.env V.omega))
    (fun a => ∃ s t p q z, Packet V (a 3) (a 1) s t p q z ∧ V.atPair (a 2) z (a 0))
    (by repeat first | apply dN | apply D.some)
  obtain ⟨Bit,b⟩ := V.relate V.omega P (push k (push V.empty (V.env V.omega)))
    (fun a => ∃ i j, a 1 = V.ordered i j ∧ (∃ n s t p q z, (Packet V (a 4) n s t p q z ∧ V.atPair (a 2) z (a 0)) ∧
      ((i = a 3 ∧ V.mem j s) ∨ (i ≠ a 3 ∧ V.mem j t))))
    (by
      apply D.some; apply D.some
      apply D.both
      · sets16410
      apply D.some; apply D.some; apply D.some; apply D.some; apply D.some; apply D.some
      apply D.both
      · apply D.both
        · exact dPacket V 15 5 4 3 2 1 0
        · sets16410
      · sets16410)
  obtain ⟨Ent,e⟩ := V.relate V.omega W (push k (push V.empty (V.env V.omega)))
    (fun a => ∃ flag i j sub, sub = V.ordered i j ∧ a 1 = V.ordered flag sub ∧
      (∃ n s t p q z, (Packet V (a 4) n s t p q z ∧ V.atPair (a 2) z (a 0)) ∧
        ((flag = a 3 ∧ V.atPair p i j) ∨ (flag ≠ a 3 ∧ V.atPair q i j))))
    (by
      apply D.some; apply D.some; apply D.some; apply D.some
      apply D.both
      · sets16410
      apply D.both
      · sets16410
      apply D.some; apply D.some; apply D.some; apply D.some; apply D.some; apply D.some
      apply D.both
      · apply D.both
        · exact dPacket V 17 5 4 3 2 1 0
        · sets16410
      · sets16410)

  refine ⟨P,W,L,Bit,Ent,hP,hW,⟨l.1,?_⟩,⟨b.1,?_⟩,⟨e.1,?_⟩⟩
  · intro c n hc hn
    exact l.2 _ _ hc hn
  · intro c p hc hp
    refine (b.2 _ _ hc hp).trans ?_
    constructor
    · rintro ⟨i,j,h,n,s,t,p,q,z,a,j'⟩
      exact ⟨i,j,h,n,s,t,p,q,⟨z,a⟩,j'⟩
    · rintro ⟨i,j,h,n,s,t,p,q,⟨z,a⟩,j'⟩
      exact ⟨i,j,h,n,s,t,p,q,z,a,j'⟩
  · intro c p hc hp
    refine (e.2 _ _ hc hp).trans ?_
    constructor
    · rintro ⟨i,j,k,m,h,h',n,s,t,p,q,z,a,j'⟩
      exact ⟨i,j,k,m,h,h',n,s,t,p,q,⟨z,a⟩,j'⟩
    · rintro ⟨i,j,k,m,h,h',n,s,t,p,q,⟨z,a⟩,j'⟩
      exact ⟨i,j,k,m,h,h',n,s,t,p,q,z,a,j'⟩


end IU13B1.Skipped
