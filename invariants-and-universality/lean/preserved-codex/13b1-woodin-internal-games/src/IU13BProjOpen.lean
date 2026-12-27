import IU13BProjWords

/-! An open matrix is the union of exactly the named internal cylinders
contained in it. The same numbering works simultaneously for all matrices. -/
namespace IU13B.ModelBT.Wadge.Projective
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}} {d R r x y a b n s t p q z X Y P Q : M.obj}

def Contained (M : ZFCModel.{u}) (o C R z : M.obj) :=
  ∀ n s t p q, Packet M o n s t p q z → ∀ x y a b,
    M.mem x C → M.mem y C → M.Map a o o → M.Map b o o →
      PrefixFits M n s t p q x y a b → matrix M R x y a b

theorem dContained (M : ZFCModel.{u}) (o C R z : Nat) :
    M.D (fun t => Contained M (t o) (t C) (t R) (t z)) := by
  unfold Contained
  repeat first | apply dPacket | apply dPrefixFits | apply dMatrix | apply D.graph | apply D.atom |
    apply D.every | apply D.imp

theorem real_parameter (m : Numbering M d) (R : M.obj) :
    ∃ r, real M r ∧ ∀ n s t p q z, Packet M M.omega n s t p q z →
      ((∃ i, M.atPair d z i ∧ M.mem i r) ↔ Contained M M.omega (M.power M.omega) R z) := by
  obtain ⟨T,h,k,w⟩ := m
  obtain ⟨S,l⟩ := M.cut T (push M.omega (push (M.power M.omega) (M.env R)))
    (fun a => Contained M (a 1) (a 2) (a 3) (a 0)) (by apply dContained)
  obtain ⟨r,hr,u⟩ := code_table h k (S := S) (fun _ e => ((l _).mp e).1)
  exact ⟨r,hr,fun n s t p q z e => (u z).symm.trans
    ((l z).trans (and_iff_right ((w z).mpr ⟨n,s,t,p,q,e⟩)))⟩

theorem common {a' : M.obj} (ma : M.Map a M.omega M.omega)
    (mb : M.Map a' M.omega M.omega) (mp : M.Map p n M.omega) (h : M.sub p a) (k : M.sub p a') :
    extendsAt M n a a' := fun _ hi =>
  (map_at ma (h _ (mp.2 _ hi).2)).trans (map_at mb (k _ (mp.2 _ hi).2)).symm

theorem matched {x' y' a' b' : M.obj} (u : Packet M M.omega n s t p q z)
    (ma : M.Map a M.omega M.omega) (mb : M.Map b M.omega M.omega)
    (ma' : M.Map a' M.omega M.omega) (mb' : M.Map b' M.omega M.omega)
    (h : PrefixFits M n s t p q x y a b) (k : PrefixFits M n s t p q x' y' a' b') :
    same M n x x' ∧ same M n y y' ∧ extendsAt M n a a' ∧ extendsAt M n b b' :=
  ⟨fun _ hi => (h.1 _ hi).trans (k.1 _ hi).symm,
    fun _ hi => (h.2.1 _ hi).trans (k.2.1 _ hi).symm,
    common ma ma' u.2.2.2.1 h.2.2.1 k.2.2.1,common mb mb' u.2.2.2.2.1 h.2.2.2 k.2.2.2⟩

theorem packet_at (x y : M.obj) (ma : M.Map a M.omega M.omega)
    (mb : M.Map b M.omega M.omega) (hn : M.mem n M.omega) :
    ∃ s t p q z, Packet M M.omega n s t p q z ∧ PrefixFits M n s t p q x y a b := by
  obtain ⟨s,_,hs⟩ := truncate hn x
  obtain ⟨t,_,ht⟩ := truncate hn y
  obtain ⟨p,mp,hp⟩ := restrict_map ma (M.omega_ord.1 _ hn)
  obtain ⟨q,mq,hq⟩ := restrict_map mb (M.omega_ord.1 _ hn)
  refine ⟨s,t,p,q,_,⟨hn,fun _ e => ((hs _).mp e).1,fun _ e => ((ht _).mp e).1,
    mp,mq,_,_,_,rfl,rfl,rfl,rfl⟩,?_,?_,hp,hq⟩
  · exact fun i hi => ((hs i).trans (and_iff_right hi)).symm
  · exact fun i hi => ((ht i).trans (and_iff_right hi)).symm

theorem open_code (m : Numbering M d) (h : OpenMatrix M R) :
    ∃ r, real M r ∧ ∀ x y a b, real M x → real M y →
      M.Map a M.omega M.omega → M.Map b M.omega M.omega →
        (matrix M R x y a b ↔ Hit M M.omega d r x y a b) := by
  obtain ⟨r,hr,k⟩ := real_parameter m R
  refine ⟨r,hr,?_⟩
  intro x y a b hx hy ma mb
  constructor
  · intro v
    obtain ⟨n,hn,w⟩ := h x y a b hx hy ma mb v
    obtain ⟨s,t,p,q,z,u,c⟩ := packet_at x y ma mb hn
    have inside : Contained M M.omega (M.power M.omega) R z := by
      intro i S T P Q u' x' y' a' b' hx' hy' ma' mb' c'
      obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := packet_unique u u'
      obtain ⟨f,g,j,l⟩ := matched u ma mb ma' mb' c c'
      exact w _ _ _ _ hx' hy' ma' mb' f g j l
    obtain ⟨i,j,l⟩ := (k _ _ _ _ _ _ u).mpr inside
    exact ⟨n,s,t,p,q,z,i,u,c,j,l⟩
  · rintro ⟨n,s,t,p,q,z,i,u,c,j,l⟩
    exact (k _ _ _ _ _ _ u).mp ⟨i,j,l⟩ n s t p q u x y a b hx hy ma mb c

end IU13B.ModelBT.Wadge.Projective
