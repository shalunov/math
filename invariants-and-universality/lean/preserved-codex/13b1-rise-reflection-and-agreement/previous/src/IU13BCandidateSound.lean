import IU13BCandidateDiagram

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

theorem ext_iff (d : M.Rel M.omega M.omega R (Bit M h t r)) :
    Ext M M.omega h t r ↔ Extensional M R := by
  constructor
  · intro a i j hi hj u
    exact a i hi j hj (fun k hk => (d.2 _ _ hk hi).symm.trans ((u k hk).trans (d.2 _ _ hk hj)))
  intro a i hi j hj u
  exact a i j hi hj (fun k hk => (d.2 _ _ hk hi).trans ((u k hk).trans (d.2 _ _ hk hj).symm))

theorem bit_iff (d : M.Rel M.omega M.omega R (Bit M h t r))
    (c : CollapseOf M M.omega R f T) (hi : M.mem i M.omega) (hj : M.mem j M.omega) :
    Bit M h t r i j ↔ M.mem (M.app f i) (M.app f j) :=
  (d.2 _ _ hi hj).symm.trans (c.2.2.2 _ _ _ _ hi hj (c.1.2 _ hi).2 (c.1.2 _ hj).2)

theorem numbers_correct (d : M.Rel M.omega M.omega R (Bit M h t r))
    (c : CollapseOf M M.omega R f T) (num : Naturals M M.omega h t s r)
    (hn : M.mem n M.omega) (hi : M.mem i M.omega) (p : Bit M h s r n i) :
    M.app f i = n := by
  obtain ⟨B,b⟩ := M.cut M.omega (push M.omega (push h (push s (push r (M.env f)))))
    (fun a => ∃ i z, M.mem i (a 1) ∧ Bit M (a 2) (a 3) (a 4) (a 0) i ∧
      M.atPair (a 5) i z ∧ ¬ z = a 0)
    (by repeat first | apply dBit | apply ZFCModel.D.atPair | apply ZFCModel.D.atom |
      apply ZFCModel.D.neg | apply ZFCModel.D.equal | apply ZFCModel.D.both | apply ZFCModel.D.some)
  change ∀ k, M.mem k B ↔ M.mem k M.omega ∧ ∃ j z, M.mem j M.omega ∧ Bit M h s r k j ∧
    M.atPair f j z ∧ ¬z = k at b
  apply Classical.byContradiction
  intro ne
  obtain ⟨m,hm,min⟩ := M.laws.foundation B
    (nonempty_set ((b n).mpr ⟨hn,i,_,hi,p,(c.1.2 i hi).2,ne⟩))
  obtain ⟨mo,j,z,hj,v,l,bad⟩ := (b m).mp hm
  have below {k a} (hk : M.mem k m) (ha : M.mem a M.omega) (u : Bit M h s r k a) :
      M.app f a = k := Classical.byContradiction fun no =>
    min k hk ((b k).mpr ⟨M.omega_ord.1 _ mo _ hk,a,_,ha,u,(c.1.2 _ ha).2,no⟩)
  apply bad
  rw [←map_at c.1 l]
  apply M.laws.ext
  intro y
  constructor
  · intro w
    obtain ⟨a,ha,q⟩ := c.2.1 _ (c.2.2.1 _ (c.1.2 _ hj).1 _ w)
    rw [←map_at c.1 q] at w
    obtain ⟨k,_,hk,e⟩ := (num.2 _ mo _ hj v a ha).mp ((bit_iff d c ha hj).mpr w)
    rw [←map_at c.1 q,below hk ha e]
    exact hk
  intro yk
  have yo := M.omega_ord.1 _ mo _ yk
  obtain ⟨a,ha,e⟩ := num.1 _ yo
  have w := (bit_iff d c ha hj).mp ((num.2 _ mo _ hj v a ha).mpr ⟨y,yo,yk,e⟩)
  rwa [below yk ha e] at w

theorem represents_correct {b : M.obj → Prop} (d : M.Rel M.omega M.omega R (Bit M h t r))
    (c : CollapseOf M M.omega R f T) (num : Naturals M M.omega h t s r)
    (hi : M.mem i M.omega) (p : Represents M M.omega h t s r i b)
    (hx : real M x) (q : ∀ n, M.mem n M.omega → (M.mem n x ↔ b n)) : M.app f i = x := by
  apply M.laws.ext
  intro n
  constructor
  · intro v
    obtain ⟨j,hj,a⟩ := c.2.1 _ (c.2.2.1 _ (c.1.2 _ hi).1 _ v)
    rw [←map_at c.1 a] at v
    obtain ⟨k,hk,z,t'⟩ := (p _ hj).mp ((bit_iff d c hj hi).mpr v)
    rw [←map_at c.1 a,numbers_correct d c num hk hj z]
    exact (q _ hk).mpr t'
  intro m
  have hn := (M.laws.power_spec _ _).mp hx _ m
  obtain ⟨j,hj,z⟩ := num.1 _ hn
  have u := (bit_iff d c hj hi).mp ((p _ hj).mpr ⟨n,hn,z,(q n hn).mp m⟩)
  rwa [numbers_correct d c num hn hj z] at u

def CandidateTruth (M : ZFCModel.{0}) (φ : Formula) (w x y : M.obj) :=
  ∃ T, M.isTrans T ∧ M.Equinum M.omega T ∧ M.sub M.omega T ∧
    M.mem x T ∧ M.mem y T ∧ M.mem w T ∧ Sat M T M.mem (push x (push y (M.env w))) φ

theorem sound {φ : Formula} (hx : real M x) (hy : real M y) (hw : real M w)
    (d : M.Rel M.omega M.omega R (Bit M h t r)) (l : Founded M R)
    (diag : Diagram M φ M.omega h t s g u v r w)
    (args : ∀ n, M.mem n M.omega → Arguments M h g u v r x y n) : CandidateTruth M φ w x y := by
  obtain ⟨e,num,i,hi,j,hj,k,hk,a,b,z,q⟩ := diag
  obtain ⟨f,T,c,m⟩ := collapse l ((ext_iff d).mp e)
  have ix := represents_correct d c num hi a hx (fun _ hn => (args _ hn).1)
  have jy := represents_correct d c num hj b hy (fun _ hn => (args _ hn).2)
  have kw := represents_correct d c num hk z hw (fun _ _ => Iff.rfl)
  refine ⟨T,c.2.2.1,⟨f,c.1,m,?_⟩,?_,ix ▸ (c.1.2 _ hi).1,jy ▸ (c.1.2 _ hj).1,
    kw ▸ (c.1.2 _ hk).1,?_⟩
  · intro a ha
    obtain ⟨n,hn,b'⟩ := c.2.1 _ ha
    exact ⟨n,hn,map_at c.1 b'⟩
  · intro n hn
    obtain ⟨i',hi',u'⟩ := num.1 _ hn
    exact numbers_correct d c num hn hi' u' ▸ (c.1.2 _ hi').1
  have eq : M.app f ∘ push i (push j (M.env k)) = push x (push y (M.env w)) := by
    funext a'
    rcases a' with _|_|n
    · exact ix
    · exact jy
    exact kw
  rw [←eq]
  exact (truth_collapse d c m φ _ (by rintro (_|_|n); exact hi; exact hj; exact hk)).mp q

end IU13B.ModelBT.Wadge.Projective.Candidate
