import IU4102MatchRealize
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


theorem ColumnBank.incidenceDepth (H : ZF V) (hw : omega w)
    (bank : ColumnBank w a I z o e N) (ia : i ∈ a) (j : V) :
    ∃ b, b ∈ w ∧ (∃ r, val e i r ∧ r ∈ b) ∧ (j ∈ a → ∃ r, val e j r ∧ r ∈ b) := by
  obtain ⟨r,ir⟩ := total bank.enumeration ia
  obtain ⟨c,cw,rc⟩ := hw.1.2 r (typed bank.enumeration ir).2
  by_cases ja : j ∈ a
  · obtain ⟨s,js⟩ := total bank.enumeration ja
    obtain ⟨d,dw,sd⟩ := hw.1.2 s (typed bank.enumeration js).2
    obtain ⟨b,bw,cb,db⟩ := jointLength H hw cw dw
    exact ⟨b,bw,⟨r,ir,cb _ (succMem rc)⟩,fun _ => ⟨s,js,db _ (succMem sd)⟩⟩
  exact ⟨c,cw,⟨r,ir,succMem rc⟩,fun h => (ja h).elim⟩

def FirstThree (a k i j : V) : Prop := ∀ r, r ∈ a → r = k ∨ r = i ∨ r = j

theorem firstThreeOfHeight (zk : void k) (ki : succ k i) (ij : succ i j)
    (ha : a = j ∨ succ j a) : FirstThree a k i j := by
  intro r ra
  have rj : r ∈ j ∨ r = j := by
    rcases ha with rfl|ja
    · exact .inl ra
    exact (ja _).mp ra
  rcases rj with rj|rfl
  · rcases (ij _).mp rj with ri|rfl
    · exact .inl (((ki _).mp ri).resolve_left (zk _))
    exact .inr (.inl rfl)
  exact .inr (.inr rfl)

theorem PostCopy.actualWindow (H : ZF V) (trees : AddressTrees w a L W)
    (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x)
    (zk : void k) (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (height : FirstThree a k i j)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (post : PostCopy w a L W k i j l p q D)
    (marks : MarkBank w a L W S) (per : TreeAction w a L W U)
    (raw : RawAddressData w a D) (raw' : RawAddressData w a Z)
    (payload : MarkedPayloads S U D k Z) (edges : MarkedLinks e S U c D Z)
    (ei : ∃ r, val e i r ∧ r ∈ c) (ej : j ∈ a → ∃ r, val e j r ∧ r ∈ c)
    (dw : d ∈ w) :
    ∃ T R Y, Grows w a L W S U T R ∧ DiagramMove w a L W R D Y ∧
      Near w I z o N d Z Y ∧ RecordedWindow w L W I z o N T R D d := by
  obtain ⟨b,bw,bd⟩ := slotBound H trees.nats num bank dw
  have fit := StripFit.fromMarks ki ij per raw' payload edges ei ej b
  obtain ⟨T,R,Y,gr,mv,ok,h₀,h₁,h₂⟩ :=
    post.completeStrip H trees zz tr zk ki ij ia bw marks per raw raw' fit
  have low := ok.readings H zk ki ij raw' mv h₀ h₁ h₂
  obtain ⟨T',bank',inc,rec'⟩ := gr.1.recordWindow H trees num bank mv dw
  refine ⟨T',R,Y,gr.chain ⟨bank',mv.per,inc,fun _ _ _ _ x => x⟩,mv,?_,rec'⟩
  intro t r x y p q td pos xp xq
  have ra := (pos.extent bank).2.1
  obtain ⟨xb,yb⟩ := bd _ _ _ _ td pos
  exact low _ _ _ _ _ ra (height r ra) xb yb xp xq


end IU4102.Native
