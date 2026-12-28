import IU13BNativePayoffHitBank
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.StemCode
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
namespace IU13B1.Skipped
variable {V : ZFCModel.{0}}

def NativeNumericHit (V : ZFCModel.{0}) (π L B E R x y a b : V.obj) :=
  ∃ c, V.mem c V.omega ∧ V.mem c R ∧
   ∃ n, V.mem n V.omega ∧ V.atPair L c n ∧
    (∀ i, V.mem i V.omega → V.mem i n →
      (V.mem i x ↔ V.atPair B c (V.ordered V.empty i)) ∧
      (V.mem i y ↔ V.atPair B c (V.ordered V.one i))) ∧
    ∀ i, V.mem i V.omega → ∀ j, V.mem j V.omega →
      (V.atPair E c (V.ordered V.empty (V.ordered i j)) → Bit V π a i j) ∧
      (V.atPair E c (V.ordered V.one (V.ordered i j)) → Bit V π b i j)

theorem native_numeric_hit {π k L B E R x y a b A C P W : V.obj}
    (num : Numbering V k)
    (ar : ∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π a i j ↔ V.atPair A i j))
    (br : ∀ i j, V.mem i V.omega → V.mem j V.omega → (Bit V π b i j ↔ V.atPair C i j))
    (hp : V.Product V.omega V.omega P) (hw : V.Product V.omega P W)
    (l : V.Rel V.omega V.omega L (NativePacketLength V k))
    (bs : V.Rel V.omega P B (fun c p => ∃ i j, p = V.ordered i j ∧ NativePacketBit V k V.empty c i j))
    (es : V.Rel V.omega W E (fun c p => ∃ a i j sub, sub = V.ordered i j ∧
      p = V.ordered a sub ∧ NativePacketEntry V k V.empty c a i j)) :
    NativeNumericHit V π L B E R x y a b ↔ Hit V V.omega k R x y A C := by
  have w₀ := V.laws.infinity.1.1
  have w₁ : V.mem V.one V.omega := V.laws.infinity.1.2 _ w₀
  have ne : V.one ≠ V.empty := by
    intro h
    have h₀ : V.mem V.empty V.one := (V.mem_succ V.empty V.empty).mpr (.inr rfl)
    exact V.laws.empty_spec V.empty (h ▸ h₀)

  have pack {c n s t p q : V.obj} (cw : V.mem c V.omega)
      (pk : NativeNumberedPacket V k c n s t p q) :
      (∀ f i, V.mem f V.omega → V.mem i V.omega →
        (V.atPair B c (V.ordered f i) ↔
          (f = V.empty ∧ V.mem i s) ∨ (f ≠ V.empty ∧ V.mem i t))) ∧
      ∀ f i j, V.mem f V.omega → V.mem i V.omega → V.mem j V.omega →
        (V.atPair E c (V.ordered f (V.ordered i j)) ↔
          (f = V.empty ∧ V.atPair p i j) ∨ (f ≠ V.empty ∧ V.atPair q i j)) := by
    refine ⟨?_,?_⟩
    · intro f i fw iw
      refine (bs.2 _ _ cw ((hp _).mpr ⟨f,i,fw,iw,rfl⟩)).trans ?_
      constructor
      · rintro ⟨f',i',eq,n',s',t',p',q',other,h⟩
        obtain ⟨rfl,rfl⟩ := ordered_inj eq
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := native_numbered_packet_unique num other pk
        exact h
      · exact fun h => ⟨f,i,rfl,n,s,t,p,q,pk,h⟩
    · intro f i j fw iw jw
      refine (es.2 _ _ cw ((hw _).mpr ⟨f,_,fw,(hp _).mpr ⟨i,j,iw,jw,rfl⟩,rfl⟩)).trans ?_
      constructor
      · rintro ⟨f',i',j',sub,he,outer,n',s',t',p',q',other,h⟩
        rw [he] at outer
        obtain ⟨ef,inner⟩ := ordered_inj outer
        obtain ⟨ei,ej⟩ := ordered_inj inner
        subst f'; subst i'; subst j'
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := native_numbered_packet_unique num other pk
        exact h
      · exact fun h => ⟨f,i,j,_,rfl,rfl,n,s,t,p,q,pk,h⟩
  constructor
  · rintro ⟨c,cw,cR,n,nw,cn,bin,nat⟩
    obtain ⟨s,t,p,q,pk⟩ := (l.2 _ _ cw nw).mp cn
    obtain ⟨bt,et⟩ := pack cw pk
    obtain ⟨obj,pp,kc⟩ := pk
    refine ⟨n,s,t,p,q,obj,c,pp,⟨?_,?_,?_,?_⟩,kc,cR⟩
    · intro i hi
      exact ((bin _ (V.omega_ord.1 _ nw _ hi) hi).1).trans
        ((bt _ _ w₀ (V.omega_ord.1 _ nw _ hi)).trans
          ⟨fun h => h.elim And.right (fun z => (z.1 rfl).elim),fun z => .inl ⟨rfl,z⟩⟩)
    · intro i hi
      exact ((bin _ (V.omega_ord.1 _ nw _ hi) hi).2).trans
        ((bt _ _ w₁ (V.omega_ord.1 _ nw _ hi)).trans
          ⟨fun h => h.elim (fun z => (ne z.1).elim) And.right,fun z => .inr ⟨ne,z⟩⟩)
    · intro row h
      obtain ⟨i,hi,rfl⟩ := pp.2.2.2.1.1 _ h
      have iw := V.omega_ord.1 _ nw _ hi
      have jw := (pp.2.2.2.1.2 _ hi).1
      exact (ar _ _ iw jw).mp ((nat _ iw _ jw).1
        ((et _ _ _ w₀ iw jw).mpr (.inl ⟨rfl,h⟩)))
    · intro row h
      obtain ⟨i,hi,rfl⟩ := pp.2.2.2.2.1.1 _ h
      have iw := V.omega_ord.1 _ nw _ hi
      have jw := (pp.2.2.2.2.1.2 _ hi).1
      exact (br _ _ iw jw).mp ((nat _ iw _ jw).2
        ((et _ _ _ w₁ iw jw).mpr (.inr ⟨ne,h⟩)))
  · rintro ⟨n,s,t,p,q,obj,c,pp,⟨xs,yt,pa,qb⟩,kc,cR⟩
    obtain ⟨T,km,_,_⟩ := num
    have cw := (pair_domain km kc).2
    have nw := pp.1
    have pk : NativeNumberedPacket V k c n s t p q := ⟨obj,pp,kc⟩
    obtain ⟨bt,et⟩ := pack cw pk
    refine ⟨c,cw,cR,n,nw,(l.2 _ _ cw nw).mpr ⟨s,t,p,q,pk⟩,?_ ,?_⟩
    · intro i iw hi
      exact ⟨(xs _ hi).trans ⟨fun h => (bt _ _ w₀ iw).mpr (.inl ⟨rfl,h⟩),
          fun h => ((bt _ _ w₀ iw).mp h).elim And.right (fun z => (z.1 rfl).elim)⟩,
        (yt _ hi).trans ⟨fun h => (bt _ _ w₁ iw).mpr (.inr ⟨ne,h⟩),
          fun h => ((bt _ _ w₁ iw).mp h).elim (fun z => (ne z.1).elim) And.right⟩⟩
    · intro i iw j jw
      exact ⟨fun h => (ar _ _ iw jw).mpr (pa _ (((et _ _ _ w₀ iw jw).mp h).elim And.right (fun z => (z.1 rfl).elim))),
        fun h => (br _ _ iw jw).mpr (qb _ (((et _ _ _ w₁ iw jw).mp h).elim (fun z => (ne z.1).elim) And.right))⟩

end IU13B1.Skipped
