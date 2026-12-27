import IU4102LockCitations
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



def CandidateWord (w k p₄ p₅ D t f s d n Y₀ Y₁ b : V) : Prop :=
  ∃ r l Z₀ Z₁, maps r w w ∧ SameWord s r d ∧ sub d l ∧
    Passes w D r ∧ Served w D n r l ∧ val p₄ r Z₀ ∧ val p₅ r Z₁ ∧
    KeepPayloads k b Y₀ Z₀ ∧ KeepPayloads k b Y₁ Z₁ ∧ ¬ Observed t f Z₀ Z₁

def Candidates (w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ r : V) : Prop :=
  ∀ U₀ U₁ Y₀ Y₁ s d n b, DiagramMove w a L W U₀ D₀ Y₀ → DiagramMove w a L W U₁ D₁ Y₁ →
    maps s w w → d ∈ w → n ∈ w → b ∈ w → CitesBottom w I z o N k u v r s U₀ U₁ d → CandidateWord w k p₄ p₅ D t f s d n Y₀ Y₁ b

theorem PayloadSections.candidates (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (chart : PhysicalChart w a I z o N X p)
    (mask : ∀ j, j ∈ S' ↔ j ∈ w ∧ HeadMask w I z o N k j)
    (pair' : IndependentChart w X p u v S' g p₄ p₅) (ki : succ k i) (ia : i ∈ a) (zk : void k) (ad : AD w) (tests : RealTests w D)
    (miss : MissesThroughout w t f p₄ p₅ D)
    (supply : PayloadSections w a L W I z o N k u v D r) (r₀ : val p₄ r A) (r₁ : val p₅ r G)
    (left : RawBelow A D₀ i) (right' : RawBelow G D₁ i) : Candidates w a L W I z o N k u v p₄ p₅ D t f D₀ D₁ r := by
  intro U₀ U₁ Y₀ Y₁ s d n b mv₀ mv₁ gs dw nw bw cites
  have prod := pair'.splice.product
  obtain ⟨M,strip⟩ := bank.strip H k b
  obtain ⟨x,y,x₀,x₁,q,rx,ry,mx,my',q₀,q₁,safe⟩ :=
    supply.atWindow H trees num bank prod ad tests (typed pair'.graphs.1 r₀).1 bw strip
      mv₀.per mv₁.per
  obtain ⟨s',gs',word,lock⟩ := cites.align H trees num bank ki ia zk prod strip mv₀.per mv₁.per rx ry mx my' q₀ q₁ gs dw
  obtain ⟨r',l,gr',qr,pre,dl,pass,serve⟩ := safe s' d n gs' lock dw nw
  obtain ⟨z',rz,zA⟩ := (pair'.fst _ _).mp r₀
  cases unique prod.fst rx rz
  have yg := (pair'.emptySplice H mask zk rx ry _).mp r₁
  obtain ⟨V₀,xz⟩ := total chart.fn mx.1
  obtain ⟨V₁,yz⟩ := total chart.fn my'.1
  obtain ⟨Z₀,rv⟩ := total pair'.graphs.1 gr'
  obtain ⟨Z₁,rt⟩ := total pair'.graphs.2 gr'
  obtain ⟨p₀,p₁⟩ := IndependentChart.keepStrip H trees num bank chart mask pair' ki ia zk bw strip qr
    ((pair'.fst _ _).mpr ⟨_,q₀,xz⟩) ((pair'.emptySplice H mask zk q₀ q₁ _).mpr yz) rv rt
  exact ⟨r',l,Z₀,Z₁,gr',word.trans pre,dl,pass,serve,rv,rt,
    (chart.moveBelow H trees num bank ia mv₀ left zA xz mx).keep ki p₀,
    (chart.moveBelow H trees num bank ia mv₁ right' yg yz my').keep ki p₁,
    fun eq => miss _ gr' pass ⟨_,_,rv,rt,eq⟩⟩

theorem Served.prolong (served : Served w T i s b) (word : SameWord s r d)
    (bd : sub b d) (dl : sub d l) (lw : l ∈ w) : Served w T i r l :=
  ⟨lw,fun y gy same => served.2 y gy ((word.trans (same.cut dl)).cut bd)⟩

def MarkedPayloads (S U D k Z : V) : Prop :=
  ∀ m l x, row S k m → rel U k m l → rel D k m x → rel Z k l x

theorem KeepPayloads.marked (zk : void k) (move : DiagramMove w a L W U D Y)
    (bound : ∀ l, MarkedTarget S U k l → l ∈ b) (keep : KeepPayloads k b Y Z) :
    MarkedPayloads S U D k Z :=
  fun m l x sm ml mx => keep l x (bound l ⟨m,sm,ml⟩) (move.bottomFixed zk ml mx)


end IU4102.Native
