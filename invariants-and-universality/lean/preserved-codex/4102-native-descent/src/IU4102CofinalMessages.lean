import IU4102SymbolRecordBank
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

/-- Scheduling by actual request index, not necessarily by distinct
requested ranks. Earlier physical rungs through d are protected. -/
def LegalMessageSlot (L a M d n R k : V) : Prop :=
  d ∈ k ∧
  (∀ t, val M n t → ∃ r, rel L a k r ∧ le t r) ∧
  ∀ m v, val R m v → v ∈ k

def legalMessageSlotF (L a M d n R k : Nat) : F :=
  both (.mem d k) <|
    both (.all (.imp (valF (M+1) (n+1) 0)
      (ex (both (relF (L+2) (a+2) (k+2) 0) (alt (.mem 1 0) (.eq 1 0)))))) <|
    .all <| .all <| .imp (valF (R+2) 1 0) (.mem 0 (k+2))

theorem legalMessageSlotS (s : Nat → V) (L a M d n R k : Nat) :
    sat (legalMessageSlotF L a M d n R k) s ↔
      LegalMessageSlot (s L) (s a) (s M) (s d) (s n) (s R) (s k) := by
  simp only [legalMessageSlotF,LegalMessageSlot,andS,sat,valS,exS,relS,orS,le,push]

def firstMessageSlotF (w L a M d n R k : Nat) : F :=
  both (.mem k w) <| both (legalMessageSlotF L a M d n R k) <|
    .all <| .imp (.mem 0 (k+1)) <| .imp (legalMessageSlotF (L+1) (a+1) (M+1) (d+1) (n+1) (R+1) 0) .bot

theorem firstMessageSlotS (s : Nat → V) (w L a M d n R k : Nat) :
    sat (firstMessageSlotF w L a M d n R k) s ↔
      firstOn (s w) (LegalMessageSlot (s L) (s a) (s M) (s d) (s n) (s R)) (s k) := by
  simp only [firstMessageSlotF,firstOn,andS,sat,legalMessageSlotS,push,Not]

theorem legalMessageSlotExists (H : ZF V) {w a L M d n R : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L)
    (dom : ∀ n, LadderDomain L a n ↔ n ∈ w)
    (gM : maps M w a) (dw : d ∈ w) (nw : n ∈ w) (gR : maps R n w) :
    ∃ k, k ∈ w ∧ LegalMessageSlot L a M d n R k := by
  have ow := omegaOrd H hw
  obtain ⟨b,bb⟩ := finiteMapBound H hw ow dw nw gR
  obtain ⟨t,nt⟩ := total gM nw
  obtain ⟨j,r,jw,jr,tr⟩ := topLadderAt H ha la lad hw dom t (typed gM nt).2
  obtain ⟨s,sw,bs,js⟩ := upperPair H ow bb.1 jw
  obtain ⟨v,vw,dv,sv⟩ := upperPair H ow dw sw
  obtain ⟨k,kw,sk⟩ := hw.1.2 v vw
  have sv' := leSub H (ordMember ow sw) (ordMember ow vw) sv
  have sk' : s ∈ k := (sk s).mpr sv'
  have bk : b ∈ k := (leSub H (ordMember ow bb.1) (ordMember ow sw) bs).elim
    (fun e => (ordMember ow kw).1 s sk' b e) (fun e => e.symm ▸ sk')
  have dk := (sk d).mpr (leSub H (ordMember ow dw) (ordMember ow vw) dv)
  have jk : j ∈ k := (leSub H (ordMember ow jw) (ordMember ow sw) js).elim
    (fun e => (ordMember ow kw).1 s sk' j e) (fun e => e.symm ▸ sk')
  obtain ⟨u,ku⟩ := (dom k).mpr kw
  have ru := ladderStrict lad ku jr jk
  refine ⟨k,kw,dk,?_,?_⟩
  · intro q nq
    have e := unique gM nq nt
    subst q
    exact ⟨u,ku,.inl ((ordMember ha (ladderRankBelow lad ku)).1 r ru t tr)⟩
  · intro m y my
    exact (bb.2 m y (typed gR my).1 my).elim
      (fun e => (ordMember ow kw).1 b bk y e) (fun e => e.symm ▸ bk)

theorem actualCofinalMessageSlots (H : ZF V) {w a L M d : V}
    (hw : omega w) (ha : ord a) (la : lim a) (lad : ladder w a L)
    (dom : ∀ n, LadderDomain L a n ↔ n ∈ w) (gM : maps M w a) (dw : d ∈ w) :
    ∃ K, maps K w w ∧ inj K ∧
      (∀ n m k l, val K n k → val K m l → n ∈ m → k ∈ l) ∧
      (∀ n k, val K n k → d ∈ k ∧ ∀ t, val M n t → ∃ r, rel L a k r ∧ le t r) := by
  have ow := omegaOrd H hw
  obtain ⟨K,hK,rec⟩ := play H ow (fun n R k => firstOn w (LegalMessageSlot L a M d n R) k)
    (firstMessageSlotF 3 4 5 6 7 2 1 0)
    (push w (push L (push a (push M fun _ => d))))
    (by intros; simp only [firstMessageSlotS,push]) (by
      intro n nw R gR
      obtain ⟨k,hk⟩ := firstExists H ow (LegalMessageSlot L a M d n R)
        (legalMessageSlotF 1 2 3 4 5 6 0) (push L (push a (push M (push d (push n fun _ => R)))))
        (by intros; simp only [legalMessageSlotS,push]) (legalMessageSlotExists H hw ha la lad dom gM dw nw gR)
      exact ⟨k,hk.1,fun q _ => ⟨fun h => firstUnique H ow h hk,fun e => e.symm ▸ hk⟩⟩)
  have strict (n m k l : V) (nk : val K n k) (ml : val K m l) (nm : n ∈ m) : k ∈ l := by
    obtain ⟨R,r⟩ := pastExists H K m
    exact (rec m (typed hK ml).1 R r l ml).2.1.2.2 n k ((valPast r).mpr ⟨nm,nk⟩)
  refine ⟨K,hK,?_,strict,?_⟩
  · intro n m k nk mk
    rcases comparable H ow (typed hK nk).1 (typed hK mk).1 with (e|e)|e
    · exact (noSelfMem H k (strict n m k k nk mk e)).elim
    · exact e
    · exact (noSelfMem H k (strict m n k k mk nk e)).elim
  · intro n k nk
    obtain ⟨R,r⟩ := pastExists H K n
    have spec := (rec n (typed hK nk).1 R r k nk).2.1
    exact ⟨spec.1,spec.2.1⟩

end IU4102.Native
