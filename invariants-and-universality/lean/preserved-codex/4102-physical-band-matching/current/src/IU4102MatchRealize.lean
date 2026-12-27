import IU4102MatchRows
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


theorem PostCopy.completeStrip (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (post : PostCopy w a L W k i j l p e D)
    (bw : b ∈ w) (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a Z)
    (fit : StripFit k i j b S U D Z) :
    ∃ T R Y, Grows w a L W S U T R ∧ DiagramMove w a L W R D Y ∧
      StripFit k i j b T R D Z ∧ MarksThrough T R k b ∧ MarksThrough T R i b ∧
      (j ∈ a → MarksThrough T R j b) := by
  obtain ⟨S₀,U₀,g₀,ok₀,h₀⟩ := post.first.fillBottom H trees zk ki ij ia bw marks per raw raw' fit
  obtain ⟨S₁,U₁,g₁,ok₁,h₁⟩ :=
    post.next.fillFirst H trees zz tr zk ki ij ia bw g₀.1 g₀.2.1 raw ok₀
  have last : ∃ T R, Grows w a L W S₁ U₁ T R ∧ StripFit k i j b T R D Z ∧
      (j ∈ a → MarksThrough T R j b) := by
    by_cases ja : j ∈ a
    · obtain ⟨T,R,gr,ok,h⟩ := (post.last ja).fillSecond H trees zz tr zk ki ij ia ja bw g₁.1 g₁.2.1 raw ok₁
      exact ⟨T,R,gr,ok,fun _ => h⟩
    exact ⟨S₁,U₁,⟨g₁.1,g₁.2.1,fun _ _ x => x,fun _ _ _ _ x => x⟩,ok₁,fun h => (ja h).elim⟩
  obtain ⟨T,R,gr,ok,h⟩ := last
  obtain ⟨Y,ry,read⟩ := gr.2.1.diagram H trees raw
  exact ⟨T,R,Y,(g₀.chain g₁).chain gr,⟨gr.2.1,raw,ry,(read Y).mpr rfl⟩,ok,
    fun _ xb => gr.retain (g₁.retain (h₀ _ xb)),fun _ xb => gr.retain (h₁ _ xb),h⟩

theorem LinkFit.readBit (H : ZF V) (ki : succ k i) (raw : RawAddressData w a Z)
    (mv : DiagramMove w a L W U D Y) (fit : LinkFit k i b S U D Z)
    (up : MarkedTarget S U i x) (down : MarkedTarget S U k y)
    (xb : x ∈ b) (yb : y ∈ b) (xp : rel Z i x p) (xq : rel Y i x q) :
    (ColumnZero i p y ↔ ColumnZero i q y) ∧ (lim i → ∀ d, val p y d ↔ val q y d) := by
  obtain ⟨m,sm,mx⟩ := up
  obtain ⟨n,sn,ny⟩ := down
  have link := (fit _ _ _ _ sm sn mx ny xb yb).symm.trans (mv.link H ki mx ny)
  refine ⟨(succBit ki p y).trans (Iff.trans ?_ (succBit ki q y).symm),
    fun li => (li.2 ⟨k,ki⟩).elim⟩
  constructor
  · intro yp
    obtain ⟨v,xv,yv⟩ := link.mp ⟨p,xp,yp⟩
    exact mv.target.cellUnique xv xq ▸ yv
  intro yq
  obtain ⟨v,xv,yv⟩ := link.mpr ⟨q,xq,yq⟩
  exact raw.cellUnique xv xp ▸ yv

def LowerReadings (a k i j b Z Y : V) : Prop :=
  ∀ r x y p q, r ∈ a → (r = k ∨ r = i ∨ r = j) → x ∈ b → y ∈ b →
    rel Z r x p → rel Y r x q →
    (ColumnZero r p y ↔ ColumnZero r q y) ∧ (lim r → ∀ d, val p y d ↔ val q y d)

theorem StripFit.readings (H : ZF V) (zk : void k) (ki : succ k i) (ij : succ i j)
    (raw : RawAddressData w a Z) (mv : DiagramMove w a L W U D Y)
    (fit : StripFit k i j b S U D Z) (h₀ : MarksThrough S U k b)
    (h₁ : MarksThrough S U i b) (h₂ : j ∈ a → MarksThrough S U j b) :
    LowerReadings a k i j b Z Y := by
  intro r x y p q ra lo xb yb xp xq
  rcases lo with rfl|rfl|rfl
  · obtain ⟨m,sm,mx⟩ := h₀ x xb
    obtain ⟨v,mp⟩ := mv.source.cellAt ra (mv.per.types mx).2.1
    have eq := mv.target.cellUnique (mv.bottomFixed zk mx mp) xq
    subst q
    exact ⟨(fit.1 _ _ _ _ _ sm mx xb mp xp yb).symm,fun lr => (lr.1 zk).elim⟩
  · exact fit.2.1.readBit H ki raw mv (h₁ x xb) (h₀ y yb) xb yb xp xq
  exact fit.2.2.readBit H ij raw mv (h₂ ra x xb) (h₁ y yb) xb yb xp xq


end IU4102.Native
