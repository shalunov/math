import IU4102JointTransport
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

variable {w a L W k i j U D T U₀ U₁ U₂ U₃ D₀ D₁ T₀ T₁ : V}
variable {c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' : V}
variable {priv₀ priv₁ local₀ local₁ priv₀' priv₁' local₀' local₁' : Prop}

def CrossRespects (i U₀ U₁ : V) (part part' : V → V → Prop) : Prop :=
  ∀ m n r b, rel U₀ i m n → rel U₁ i r b → (part m r ↔ part' n b)

structure CrossBanks (w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁ : V) : Prop where
  left : TreeAction w a L W U₀
  right : TreeAction w a L W U₁
  prefixBank : BankBelow U₀ U₁ k
  common : CrossRespects k U₀ U₁ (SharedIndex c₀ c₁) (SharedIndex c₀' c₁')
  common₀ : CrossRespects k U₀ U₀ (SharedIndex c₀ c₀) (SharedIndex c₀' c₀')
  common₁ : CrossRespects k U₁ U₁ (SharedIndex c₁ c₁) (SharedIndex c₁' c₁')
  group₀ : CrossRespects i U₀ U₀ (InGroup p₀) (InGroup p₀')
  group₁ : CrossRespects i U₁ U₁ (InGroup p₁) (InGroup p₁')
  members : CrossRespects i U₀ U₁ (MemberPair p₀ p₁ q₀ q₁) (MemberPair p₀' p₁' q₀' q₁')
  members₀ : CrossRespects i U₀ U₀ (MemberPair p₀ p₀ q₀ q₀) (MemberPair p₀' p₀' q₀' q₀')
  members₁ : CrossRespects i U₁ U₁ (MemberPair p₁ p₁ q₁ q₁) (MemberPair p₁' p₁' q₁' q₁')
  extra₀ : CrossRespects j U₀ U₀ (InGroup e₀) (InGroup e₀')
  extra₁ : CrossRespects j U₁ U₁ (InGroup e₁) (InGroup e₁')

theorem CrossRespects.inverse {part part' : V → V → Prop} (same : CrossRespects i U₀ U₁ part part')
    (r : ∀ i m n, rel U₂ i m n ↔ rel U₀ i n m)
    (s : ∀ i m n, rel U₃ i m n ↔ rel U₁ i n m) : CrossRespects i U₂ U₃ part' part :=
  fun m n x y mn xy => (same n m y x ((r i m n).mp mn) ((s i x y).mp xy)).symm

theorem CrossBanks.inverse (H : ZF V) (pair' : CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁) :
    ∃ U₂ U₃, CrossBanks w a L W k i j c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₂ U₃ ∧
      (∀ i m n, rel U₂ i m n ↔ rel U₀ i n m) ∧ (∀ i m n, rel U₃ i m n ↔ rel U₁ i n m) := by
  obtain ⟨U₂,l,r⟩ := pair'.left.inverse H
  obtain ⟨U₃,h,s⟩ := pair'.right.inverse H
  exact ⟨U₂,U₃,⟨l,h,fun t tk m n =>
      (r t m n).trans ((pair'.prefixBank t tk n m).trans (s t m n).symm),
    pair'.common.inverse r s,pair'.common₀.inverse r r,pair'.common₁.inverse s s,
    pair'.group₀.inverse r r,pair'.group₁.inverse s s,
    pair'.members.inverse r s,pair'.members₀.inverse r r,pair'.members₁.inverse s s,
    pair'.extra₀.inverse r r,pair'.extra₁.inverse s s⟩,r,s⟩

theorem DiagramMove.crossWithin (H : ZF V) (ha : ord a) (u : DiagramMove w a L W U D T)
    {rows cols rows' cols' : V → V → Prop} (ki : succ k i)
    (dr : CrossRespects i U U rows rows') (dc : CrossRespects k U U cols cols')
    (tr : ∀ m n, rows' m n → m ∈ w ∧ n ∈ w)
    (tc : ∀ m, cols' m m → m ∈ w)
    (ok : ∀ m n l, rows m n → cols l l → (LinkBit D i m l ↔ LinkBit D i n l)) :
    ∀ m n l, rows' m n → cols' l l → (LinkBit T i m l ↔ LinkBit T i n l) := by
  intro m n l mn ll
  by_cases ia : i ∈ a
  · obtain ⟨x,xm⟩ := u.per.ontoAt ia (tr m n mn).1
    obtain ⟨y,yn⟩ := u.per.ontoAt ia (tr m n mn).2
    have ka : k ∈ a := by
      exact ha.1 i ia k (succMem ki)
    obtain ⟨z,zl⟩ := u.per.ontoAt ka (tc l ll)
    exact (u.link H ki xm zl).symm.trans ((ok x y z ((dr x m y n xm yn).mpr mn)
      ((dc z l z l zl zl).mpr ll)).trans (u.link H ki yn zl))
  have none (m : V) : ¬ LinkBit T i m l :=
    fun ⟨_,⟨_,tf,_⟩,_⟩ => ia (typed u.target.family tf).1
  exact iff_of_false (none m) (none n)

theorem CrossBanks.transport (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀' p₀' q₀' e₀' priv₀' local₀')
    (right : PairSide w a L W k i j c₁' p₁' q₁' e₁' priv₁' local₁')
    (joint : CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁)
    (u : DiagramMove w a L W U₀ D₀ T₀) (v : DiagramMove w a L W U₁ D₁ T₁)
    (pair' : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁) :
    TypedPair k i j c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' T₀ T₁ := by
  obtain ⟨prefix',cells,a₀,a₁,cross,b₀,b₁⟩ := pair'
  refine ⟨u.below H trees v ka joint.prefixBank prefix',?_,
    u.crossWithin H trees.height ki joint.group₀ joint.common₀ (InGroup.types left.classes)
      (fun _ sh => (sh.types left.common left.common).1) a₀,
    v.crossWithin H trees.height ki joint.group₁ joint.common₁ (InGroup.types right.classes)
      (fun _ sh => (sh.types right.common right.common).1) a₁,?_,
    u.crossWithin H trees.height ij joint.extra₀ joint.members₀ (InGroup.types left.extra)
      (fun _ sh => (sh.types left.classes left.classes).1) b₀,
    v.crossWithin H trees.height ij joint.extra₁ joint.members₁ (InGroup.types right.extra)
      (fun _ sh => (sh.types right.classes right.classes).1) b₁⟩
  · intro m n sh z
    obtain ⟨mw,nw⟩ := sh.types left.common right.common
    obtain ⟨r,rm⟩ := u.per.ontoAt ka mw
    obtain ⟨s',sn⟩ := v.per.ontoAt ka nw
    obtain ⟨x,rx⟩ := u.source.cellAt ka (u.per.types rm).2.1
    have sx := (cells r s' ((joint.common r m s' n rm sn).mpr sh) x).mp rx
    obtain ⟨y,my⟩ := u.target.cellAt ka mw
    obtain ⟨b,nb⟩ := v.target.cellAt ka nw
    have eq := u.coincide H trees v joint.prefixBank rm sn rx sx my nb
    subst b
    exact ⟨fun mz => (u.target.cellUnique my mz) ▸ nb,
      fun nz => (v.target.cellUnique nb nz) ▸ my⟩
  · intro m n r b group sh
    by_cases ia : i ∈ a
    · obtain ⟨mw,nw⟩ := group.types left.classes right.classes
      obtain ⟨rw,bw⟩ := sh.types left.common right.common
      obtain ⟨x,xm⟩ := u.per.ontoAt ia mw
      obtain ⟨y,yn⟩ := v.per.ontoAt ia nw
      obtain ⟨z,zr⟩ := u.per.ontoAt ka rw
      obtain ⟨t,tb⟩ := v.per.ontoAt ka bw
      exact (u.link H ki xm zr).symm.trans ((cross x y z t ((joint.members x m y n xm yn).mpr group)
        ((joint.common z r t b zr tb).mpr sh)).trans (v.link H ki yn tb))
    exact iff_of_false (fun ⟨_,⟨_,tf,_⟩,_⟩ => ia (typed u.target.family tf).1)
      (fun ⟨_,⟨_,tf,_⟩,_⟩ => ia (typed v.target.family tf).1)

theorem CrossBanks.exactRange (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (left' : PairSide w a L W k i j c₀' p₀' q₀' e₀' priv₀' local₀')
    (right' : PairSide w a L W k i j c₁' p₁' q₁' e₁' priv₁' local₁')
    (joint : CrossBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' U₀ U₁)
    (u : DiagramMove w a L W U₀ D₀ T₀) (v : DiagramMove w a L W U₁ D₁ T₁) :
    TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁ ↔ TypedPair k i j c₀' c₁' p₀' p₁' q₀' q₁' e₀' e₁' T₀ T₁ := by
  obtain ⟨U₂,U₃,back,r,s⟩ := joint.inverse H
  exact ⟨joint.transport H trees ka ki ij left' right' u v,
    back.transport H trees ka ki ij left right
      ⟨back.left,u.target,u.source,u.per.diagramReverse H back.left r trees u.source u.target u.acts⟩
      ⟨back.right,v.target,v.source,v.per.diagramReverse H back.right s trees v.source v.target v.acts⟩⟩

#print axioms CrossBanks.inverse
#print axioms DiagramMove.crossWithin
#print axioms CrossBanks.transport
#print axioms CrossBanks.exactRange
end IU4102.Native
