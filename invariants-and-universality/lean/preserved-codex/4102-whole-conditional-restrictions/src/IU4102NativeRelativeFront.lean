import IU4102NativeFillIncidence
import IU4102JointMask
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

variable {P' : V}

theorem PostCopy.completeRelativeStrip (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (post : PostCopy w a L W k i j l p e D)
    (bw : b ∈ w) (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a Z)
    (fit : RelativeStripFit k i j b S U D Z) :
    ∃ T R Y, Grows w a L W S U T R ∧ DiagramMove w a L W R D Y ∧
      RelativeStripFit k i j b T R D Z ∧ MarksThrough T R k b ∧ MarksThrough T R i b ∧
      (j ∈ a → MarksThrough T R j b) := by
  obtain ⟨S₀,U₀,g₀,ok₀,h₀⟩ := post.first.fillAtFixedLower H trees zz tr ki ij ia bw marks per raw raw' fit
  obtain ⟨S₁,U₁,g₁,ok₁,h₁⟩ :=
    post.next.fillFirstAtFixedLower H trees zz tr ki ij ia bw g₀.1 g₀.2.1 raw ok₀
  have last : ∃ T R, Grows w a L W S₁ U₁ T R ∧ RelativeStripFit k i j b T R D Z ∧
      (j ∈ a → MarksThrough T R j b) := by
    by_cases ja : j ∈ a
    · obtain ⟨T,R,gr,ok,h⟩ := (post.last ja).fillSecondAtFixedLower H trees zz tr ki ij ia ja bw g₁.1 g₁.2.1 raw ok₁
      exact ⟨T,R,gr,ok,fun _ => h⟩
    exact ⟨S₁,U₁,⟨g₁.1,g₁.2.1,fun _ _ x => x,fun _ _ _ _ x => x⟩,ok₁,fun h => (ja h).elim⟩
  obtain ⟨T,R,gr,ok,h⟩ := last
  obtain ⟨Y,ry,read⟩ := gr.2.1.diagram H trees raw
  exact ⟨T,R,Y,(g₀.chain g₁).chain gr,⟨gr.2.1,raw,ry,(read Y).mpr rfl⟩,ok,
    fun _ xb => gr.retain (g₁.retain (h₀ _ xb)),fun _ xb => gr.retain (h₁ _ xb),h⟩

theorem RelativeStripFit.readingsAtFixedLower (H : ZF V) (trees : AddressTrees w a L W) (ki : succ k i) (ij : succ i j)
    (raw : RawAddressData w a Z) (mv : DiagramMove w a L W U D Y)
    (fit : RelativeStripFit k i j b S U D Z) (h₀ : MarksThrough S U k b)
    (h₁ : MarksThrough S U i b) (h₂ : j ∈ a → MarksThrough S U j b) :
    LowerReadings a k i j b Z Y := by
  intro r x y p q ra lo xb yb xp xq
  rcases lo with rfl|rfl|rfl
  · obtain ⟨m,sm,mx⟩ := h₀ x xb
    obtain ⟨v,mp⟩ := mv.source.cellAt ra (mv.per.types mx).2.1
    have eq := mv.target.cellUnique (mv.cellUnchangedOfLowerFixed H trees fit.2.2 mx mp) xq
    subst q
    exact ⟨(fit.1.1 _ _ _ _ _ sm mx xb mp xp yb).symm,
      fun lr d => (fit.2.1 _ _ _ _ _ sm mx xb mp xp yb lr d).symm⟩
  · exact fit.1.2.1.readBit H ki raw mv (h₁ x xb) (h₀ y yb) xb yb xp xq
  exact fit.1.2.2.readBit H ij raw mv (h₂ ra x xb) (h₁ y yb) xb yb xp xq


theorem PostCopy.frontAtFixedLower (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (tail' : OutsideRows w I z o N k i j S)
    (post : PostCopy w a L W k i j l p q D)
    (marks : MarkBank w a L W T) (per : TreeAction w a L W U) (fixed : FixesBelow U k)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a Z)
    (payload : MarkedPayloads T U D k Z) (edges : MarkedLinks e T U d D Z)
    (ei : ∃ r, val e i r ∧ r ∈ d) (ej : j ∈ a → ∃ r, val e j r ∧ r ∈ d)
    (cw : c ∈ w) (cut : ∀ t, t ∈ B ↔ t ∈ c ∧ t ∉ S) :
    ∃ T' R Y, Grows w a L W T U T' R ∧ DiagramMove w a L W R D Y ∧
      FixesBelow R k ∧ Near w I z o N B Z Y ∧ RecordedWindow w L W I z o N T' R D c := by
  obtain ⟨b,bw,bd⟩ := slotBound H trees.nats num bank cw
  have fit := RelativeStripFit.fromMarks ki ij per fixed raw' payload edges ei ej b
  obtain ⟨T₀,R,Y,grows,mv,ok,h₀,h₁,h₂⟩ :=
    post.completeRelativeStrip H trees zz tr ki ij ia bw marks per raw raw' fit
  have low := ok.readingsAtFixedLower H trees ki ij raw' mv h₀ h₁ h₂
  obtain ⟨T',bank',inc,rec'⟩ := grows.1.recordWindow H trees num bank mv cw
  refine ⟨T',R,Y,grows.chain ⟨bank',mv.per,inc,fun _ _ _ _ x => x⟩,mv,ok.2.2,?_,rec'⟩
  intro t r x y p q tb pos xp xq
  obtain ⟨tc,ts⟩ := (cut _).mp tb
  obtain ⟨xb,yb⟩ := bd _ _ _ _ tc pos
  exact low _ _ _ _ _ (pos.extent bank).2.1 ((tail'.ground num bank pos).mp ts) xb yb xp xq

#print axioms PostCopy.frontAtFixedLower
end IU4102.Native
