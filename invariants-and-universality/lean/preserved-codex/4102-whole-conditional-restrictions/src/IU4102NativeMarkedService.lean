import IU4102NativeRigidPrefix
import IU4102NativeStripCarry
import IU4102LockMarked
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
variable {z₀ i₁ i₂ i₃ N : V}
variable {J₀ J₁ J₂ J₃ I₀ I₁ I₂ S₀ S₁ S₂ D₂ D₃ Y₀ Y₁ Y₂ Y₃ x₀ x₁ x₂ x₃
  y₀ y₁ y₂ y₃ w₀ w₁ w₂ z₁ z₂ z₃ X₀ X₁ X₂ G₀ G₁ G₂ H₂ G₃ a₀ a₁ a₂ f₀ f₁ f₂ f₃
  c₂ c₃ c₄ c₅ p₂ p₃ p₄ p₅ q₂ q₃ q₄ q₅ e₂ e₃ e₄ e₅ g₀ g₁ g₂ u₀ u₁ u₂ t₀ t₁ t₂
  h₀ h₁ h₂ j₀ j₁ j₂ l₀ l₁ l₂ k₀ k₁ k₂ m₂ n₂ b₂ d₀ d₁ d₂ r₂ : V}
variable {priv₀ priv₁ local₀ local₁ local₂ local₃ : Prop}
variable {u₃ s s₀ s₁ s₂ i₀ j₃ a₃ b₃ d₃ V₂ V₃ V₄ G₄ H₃ Z₀ Z₁ Z₂ Z₃ N₀ N₁ N₂ N₃ R₀ R₁ R₂ M₀ M₁ M₂ : V}



theorem StripActionCites.toSlotDigits (H : ZF V) (trees : AddressTrees w a L W)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (act : TreeAction w a L W U) (fix : FixesBelow U k) (gx : maps x w w)
    (cite : StripActionCites w I z o N L W U x y k d) :
    SlotDigits w I z o N k U x y d := by
  intro j l n m c v jd pos ml atC
  obtain ⟨b,mb⟩ := bank.slot (pos.extent bank).2.1 (act.types ml).2.1
  obtain ⟨q,gq,read⟩ := trialStream H trees.nats num gx (bank.typeOf mb).2.2
  have src := (read q).mpr rfl
  obtain ⟨q',_,read'⟩ := act.streamMotion H trees (pos.extent bank).2.1 gq
  have step := (read' q').mpr rfl
  have eq := step.eqWhenFixedBelow H trees act (pos.extent bank).2.1 gq fix
  subst q'
  exact (cite j l n q v jd pos ⟨m,b,q,ml,mb,src,step⟩).trans
    ((src.2 n v).trans ((and_iff_right atC.1).trans (atC.digit H trees.nats num bank mb x v)))

theorem KeepPayloads.markedAtFixedLower (H : ZF V) (trees : AddressTrees w a L W)
    (fix : FixesBelow U k) (move : DiagramMove w a L W U D Y)
    (bound : ∀ l, MarkedTarget S U k l → l ∈ b) (keep : KeepPayloads k b Y Z) :
    MarkedPayloads S U D k Z :=
  fun m l x sm ml mx => keep l x (bound l ⟨m,sm,ml⟩)
    (move.cellUnchangedOfLowerFixed H trees fix ml mx)

set_option maxHeartbeats 1200000 in
theorem RelativeCandidates.markedAtFixedLower (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (_mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ka : k ∈ a) (choices : RelativeCandidates w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ r) (start : PhysicalRelativeStart w a L W I z o N k u v p₄ p₅ D₀ D₁ r)
    (win : PairWindow w a L W I z o N k p₄ p₅ D₀ D₁ S₀ S₁ U₀ U₁ Y₀ Y₁ s d) (cites : CitesBottom w I z o N k u v r s U₀ U₁ d)
    (fix₀ : FixesBelow U₀ k) (fix₁ : FixesBelow U₁ k)
    (g₀ : MarkBank w a L W G₀) (g₁ : MarkBank w a L W G₁)
    (inc₀ : IncludesMarks S₀ G₀) (inc₁ : IncludesMarks S₁ G₁)
    (left : Revision w a L W k G₀ U₀ U₂) (right' : Revision w a L W k G₁ U₁ U₃) :
    MarkedRefinement w a L W I z o N e k p₄ p₅ D t f D₀ D₁ G₀ G₁ U₂ U₃ s d := by
  intro n b nw bw
  have hw := trees.nats
  have l₀ : Revision w a L W k S₀ U₀ U₂ :=
    ⟨left.per,fun _ _ _ h => left.keep _ _ _ (inc₀ _ _ h),left.before⟩
  have l₁ : Revision w a L W k S₁ U₁ U₃ :=
    ⟨right'.per,fun _ _ _ h => right'.keep _ _ _ (inc₁ _ _ h),right'.before⟩
  have fix₂ : FixesBelow U₂ k := fun j m n jk mn => fix₀ j m n jk ((left.before j jk m n).mpr mn)
  have fix₃ : FixesBelow U₃ k := fun j m n jk mn => fix₁ j m n jk ((right'.before j jk m n).mpr mn)
  have agree : BankBelow U₂ U₃ k := fun j jk m n =>
    (left.before j jk m n).symm.trans ((win.prefixEq j jk m n).trans (right'.before j jk m n))
  have fixed := cites.preserve win.win₀ win.win₁ l₀ l₁
  obtain ⟨b₀,bw₀,free₀⟩ := g₀.freeAfter H trees left.per ka
  obtain ⟨b₁,bw₁,free₁⟩ := g₁.freeAfter H trees right'.per ka
  obtain ⟨h,hw',bh,ch⟩ := jointLength H hw bw₀ bw₁
  obtain ⟨Y₂,mv₀⟩ := left.run H trees win.move₀.source
  obtain ⟨Y₃,mv₁⟩ := right'.run H trees win.move₁.source
  obtain ⟨d₀,dw₀,edge₀⟩ := g₀.edges H trees num bank left.per bw
  obtain ⟨d₁,dw₁,edge₁⟩ := g₁.edges H trees num bank right'.per bw
  obtain ⟨a₀,aw,da,ba⟩ := jointLength H hw win.length bw
  obtain ⟨a₁,cw,dc,ec⟩ := jointLength H hw dw₀ dw₁
  obtain ⟨m,mw,am,cm⟩ := jointLength H hw aw cw
  have dm : sub d m := fun x xd => am _ (da x xd)
  have bm : sub b m := fun x xb => am _ (ba x xb)
  obtain ⟨q,_,get⟩ := start _ _ _ _ mv₀ mv₁ agree
  obtain ⟨moved,record⟩ := get m mw
  have all' : CitesBottom w I z o N k u v r q U₂ U₃ m := by
    intro x y l t rx ry ql qt
    obtain ⟨ml,mt⟩ := moved x y l t rx ry ql qt
    exact ⟨ml.toSlotDigits H trees num bank left.per fix₂ (typed pair'.splice.product.fst rx).2,
      mt.toSlotDigits H trees num bank right'.per fix₃ (typed pair'.splice.product.snd ry).2⟩
  obtain ⟨_,_,_,_,_,_,atQ⟩ := record G₀ G₁ g₀ g₁
  obtain ⟨s',same,sx,sy,cite⟩ := fixed.carryAtAnyRank H trees num bank chart pair'
    win.code₀ win.code₁ win.length all' atQ.code₀ atQ.code₁
    (win.win₀.near H win.move₀ mv₀ l₀.keep) (win.win₁.near H win.move₁ mv₁ l₁.keep)
  obtain ⟨r',l,Z₀,Z₁,gr',word,ml,pass,served,code₀,code₁,keep₀,keep₁,no⟩ :=
    choices _ _ _ _ s' m n h mv₀ mv₁ fix₂ fix₃ (typed pair'.graphs.1 sx).1 mw nw hw' cite
  obtain ⟨near₀,near₁⟩ := pair'.nearPair H hw num bank chart sx sy code₀ code₁ mw word
  have first := same.trans (word.cut dm)
  have dl : sub d l := fun x xd => ml _ (dm _ xd)
  exact ⟨Y₂,Y₃,r',l,Z₀,Z₁,mv₀,mv₁,gr',first,dl,fun x xb => ml _ (bm _ xb),
    pass,served,code₀,code₁,no,fun j i x y z t jb => near₀ j i x y z t (bm _ jb),
    fun j i x y z t jb => near₁ j i x y z t (bm _ jb),
    keep₀.markedAtFixedLower H trees fix₂ mv₀ (fun x ht => bh x (Classical.byContradiction fun xb => free₀ x xb ht)),
    keep₁.markedAtFixedLower H trees fix₃ mv₁ (fun x ht => ch x (Classical.byContradiction fun xb => free₁ x xb ht)),
    edge₀.links H hw num bank mv₀ ((chart.space _).mp (typed pair'.graphs.1 code₀).2) near₀
      (fun _ jd => cm _ (dc _ jd)),
    edge₁.links H hw num bank mv₁ ((chart.space _).mp (typed pair'.graphs.2 code₁).2) near₁
      (fun _ jd => cm _ (ec _ jd)),
    fun _ _ _ le' old => old.prolong first le' dl served.1⟩


#print axioms RelativeCandidates.markedAtFixedLower
end IU4102.Native
