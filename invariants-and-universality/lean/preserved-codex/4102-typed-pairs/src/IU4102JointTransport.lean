import IU4102JointBanks
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {priv₀ priv₁ local₀ local₁ : Prop}

theorem SharedIndex.types (l : SharedLabels w a L W k c₀ priv₀)
    (r : SharedLabels w a L W k c₁ priv₁) (h : SharedIndex c₀ c₁ m n) : m ∈ w ∧ n ∈ w := by
  obtain ⟨_,u,v⟩ := h
  exact ⟨(typed l.labels u).2,(typed r.labels v).2⟩

theorem InGroup.types (l : ClassLabels w a L W i p priv₀)
    (m n : V) (h : InGroup p m n) : m ∈ w ∧ n ∈ w := by
  obtain ⟨_,u,v⟩ := h
  exact ⟨(typed l.labels u).1,(typed l.labels v).1⟩

theorem MemberPair.types (l : ClassLabels w a L W i p₀ priv₀)
    (r : ClassLabels w a L W i p₁ priv₁) (h : MemberPair p₀ p₁ q₀ q₁ m n) :
    m ∈ w ∧ n ∈ w := by
  obtain ⟨_,_,u,v,_⟩ := h
  exact ⟨(typed l.labels u).1,(typed r.labels v).1⟩

theorem JointBanks.transport (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (joint : JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁)
    (u : DiagramMove w a L W U₀ D₀ T₀) (v : DiagramMove w a L W U₁ D₁ T₁)
    (pair' : TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁) :
    TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ T₀ T₁ := by
  obtain ⟨prefix',cells,a₀,a₁,cross,b₀,b₁⟩ := pair'
  refine ⟨u.below H trees v ka joint.prefixBank prefix',?_,
    u.within H trees.height ki joint.group₀ joint.common₀ (InGroup.types left.classes)
      (fun _ sh => (sh.types left.common left.common).1) a₀,
    v.within H trees.height ki joint.group₁ joint.common₁ (InGroup.types right.classes)
      (fun _ sh => (sh.types right.common right.common).1) a₁,?_,
    u.within H trees.height ij joint.extra₀ joint.members₀ (InGroup.types left.extra)
      (fun _ sh => (sh.types left.classes left.classes).1) b₀,
    v.within H trees.height ij joint.extra₁ joint.members₁ (InGroup.types right.extra)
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

theorem JointBanks.exactRange (H : ZF V) (trees : AddressTrees w a L W)
    (ka : k ∈ a) (ki : succ k i) (ij : succ i j)
    (left : PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀)
    (right : PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁)
    (joint : JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁)
    (u : DiagramMove w a L W U₀ D₀ T₀) (v : DiagramMove w a L W U₁ D₁ T₁) :
    TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D₀ D₁ ↔ TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ T₀ T₁ := by
  obtain ⟨U₂,U₃,back,r,s⟩ := joint.inverse H
  exact ⟨joint.transport H trees ka ki ij left right u v,
    back.transport H trees ka ki ij left right
      ⟨back.left,u.target,u.source,u.per.diagramReverse H back.left r trees u.source u.target u.acts⟩
      ⟨back.right,v.target,v.source,v.per.diagramReverse H back.right s trees v.source v.target v.acts⟩⟩


end IU4102.Native
