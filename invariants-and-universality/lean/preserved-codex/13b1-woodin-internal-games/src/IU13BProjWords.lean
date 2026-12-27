import IU13BGmSepGames

/-! A single numbering, independent of every matrix, of common-length
quadruples of binary and natural words in the given first-order model. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {d R r x y a b n s t p q z X Y P Q : M.obj}

def Packet (M : ZFCModel.{u}) (o n s t p q z : M.obj) :=
  M.mem n o ∧ M.sub s n ∧ M.sub t n ∧ M.Map p n o ∧ M.Map q n o ∧
    ∃ u v w, u = M.ordered s t ∧ v = M.ordered p q ∧ w = M.ordered u v ∧ z = M.ordered n w

theorem dPacket (M : ZFCModel.{u}) (o n s t p q z : Nat) :
    M.D (fun a => Packet M (a o) (a n) (a s) (a t) (a p) (a q) (a z)) := by
  unfold Packet
  sets16410

theorem packet_eq (h : Packet M M.omega n s t p q z) :
    z = M.ordered n (M.ordered (M.ordered s t) (M.ordered p q)) := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl,rfl,rfl,e⟩ := h
  exact e

theorem packet_unique {n' s' t' p' q' : M.obj} (h : Packet M M.omega n s t p q z)
    (h' : Packet M M.omega n' s' t' p' q' z) :
    n = n' ∧ s = s' ∧ t = t' ∧ p = p' ∧ q = q' := by
  obtain ⟨i,e⟩ := ordered_inj (M := M) ((packet_eq h).symm.trans (packet_eq h'))
  obtain ⟨f,g⟩ := ordered_inj (M := M) e
  obtain ⟨u,v⟩ := ordered_inj (M := M) f
  exact ⟨i,u,v,ordered_inj (M := M) g⟩

def Numbering (M : ZFCModel.{u}) (d : M.obj) :=
  ∃ T, M.Map d T M.omega ∧ M.InjOn d T ∧
    ∀ z, M.mem z T ↔ ∃ n s t p q, Packet M M.omega n s t p q z

theorem numbering (M : ZFCModel.{u}) : ∃ d, Numbering M d := by
  obtain ⟨D,m,e⟩ := short_reals M
  obtain ⟨F,w,k⟩ := count_words M
  obtain ⟨X,hx⟩ := M.cartesian D D
  obtain ⟨Y,hy⟩ := M.cartesian F F
  obtain ⟨Z,hz⟩ := M.cartesian X Y
  obtain ⟨W,hw⟩ := M.cartesian M.omega Z
  have small := count_product hw (M.refl_bound _)
    (count_product hz (count_product hx m m) (count_product hy k k))
  obtain ⟨T,h⟩ := M.cut W (M.env M.omega)
    (fun a => ∃ n s t p q, Packet M (a 1) n s t p q (a 0))
    (by repeat first | apply dPacket | apply IU16410.ZFCModel.D.some)
  change ∀ z, M.mem z T ↔ M.mem z W ∧ ∃ n s t p q, Packet M M.omega n s t p q z at h
  obtain ⟨d,md,id'⟩ := ZFCModel.trans (sub_bound (a := T) (fun _ u => ((h _).mp u).1)) small
  refine ⟨d,T,md,id',fun z => (h _).trans ⟨And.right,fun u => ⟨?_,u⟩⟩⟩
  obtain ⟨n,s,t,p,q,hn,hs,ht,hp,hq,_,_,_,rfl,rfl,rfl,rfl⟩ := u
  have x := (hx _).mpr ⟨s,t,(e _).mpr ⟨_,hn,hs⟩,(e _).mpr ⟨_,hn,ht⟩,rfl⟩
  have y := (hy _).mpr ⟨p,q,(w _).mpr ⟨_,hn,hp⟩,(w _).mpr ⟨_,hn,hq⟩,rfl⟩
  exact (hw _).mpr ⟨_,_,hn,(hz _).mpr ⟨_,_,x,y,rfl⟩,rfl⟩

def matrix (M : ZFCModel.{u}) (R x y a b : M.obj) :=
  M.atPair R (M.ordered x y) (M.ordered a b)

theorem dMatrix (M : ZFCModel.{u}) (R x y a b : Nat) :
    M.D (fun t => matrix M (t R) (t x) (t y) (t a) (t b)) := by
  have h : M.D (fun t => ∃ u v, u = M.ordered (t x) (t y) ∧
      v = M.ordered (t a) (t b) ∧ M.atPair (t R) u v) := by int16410
  apply h.congr
  intro t
  exact ⟨by rintro ⟨_,_,rfl,rfl,p'⟩; exact p',fun p' => ⟨_,_,rfl,rfl,p'⟩⟩

def OpenMatrix (M : ZFCModel.{u}) (R : M.obj) :=
  ∀ x y a b, real M x → real M y → M.Map a M.omega M.omega → M.Map b M.omega M.omega →
    matrix M R x y a b → ∃ n, M.mem n M.omega ∧
      ∀ x' y' a' b', real M x' → real M y' → M.Map a' M.omega M.omega →
        M.Map b' M.omega M.omega → same M n x x' → same M n y y' →
          extendsAt M n a a' → extendsAt M n b b' → matrix M R x' y' a' b'

def PrefixFits (M : ZFCModel.{u}) (n s t p q x y a b : M.obj) :=
  same M n x s ∧ same M n y t ∧ M.sub p a ∧ M.sub q b

theorem dPrefixFits (M : ZFCModel.{u}) (n s t p q x y a b : Nat) :
    M.D (fun i => PrefixFits M (i n) (i s) (i t) (i p) (i q) (i x) (i y) (i a) (i b)) := by
  unfold PrefixFits same
  sets16410

def Hit (M : ZFCModel.{u}) (o d r x y a b : M.obj) :=
  ∃ n s t p q z j, Packet M o n s t p q z ∧ PrefixFits M n s t p q x y a b ∧
    M.atPair d z j ∧ M.mem j r

theorem dHit (M : ZFCModel.{u}) (o d r x y a b : Nat) :
    M.D (fun i => Hit M (i o) (i d) (i r) (i x) (i y) (i a) (i b)) := by
  unfold Hit
  repeat first | apply dPacket | apply dPrefixFits | apply D.some | apply D.both | apply D.atPair | apply D.atom

end IU13B.ModelBT.Wadge.Projective
