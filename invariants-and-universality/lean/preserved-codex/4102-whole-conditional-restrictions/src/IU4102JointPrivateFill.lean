import IU4102JointPrivateStep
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

def NoMore (i T S : V) : Prop := ∀ n, row T i n → row S i n
def noMoreF (i T S : Nat) : F := .all (.imp (rowF (T+1) (i+1) 0) (rowF (S+1) (i+1) 0))
theorem noMoreS (ρ : Nat → V) (i T S : Nat) :
    sat (noMoreF i T S) ρ ↔ NoMore (ρ i) (ρ T) (ρ S) := by
  simp only [noMoreF,NoMore,sat,rowS,push]

theorem MovedDiagram.targetRaw (H : ZF V) (trees : AddressTrees w a L W)
    (per : TreeAction w a L W U) (raw : RawAddressData w a D)
    (move : MovedDiagram w a L W U D Y) : DiagramMove w a L W U D Y := by
  obtain ⟨Z,rz,read⟩ := per.diagram H trees raw
  cases (read _).mp move
  exact ⟨per,raw,rz,move⟩

set_option maxHeartbeats 1600000 in
theorem PrivateRead.fill (H : ZF V) (trees : AddressTrees w a L W) (zz : void z₀) (tr : ∀ r n x, rel L r n x → TripleRank w a z₀ x) (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (joint : JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ U) (away : ApartRows c₀ c₂) (trial : PartTrials w a L W k i D₂ (Incident c₂)) (ki : succ k i) (ia : i ∈ a) (bw : b ∈ w) (marks : MarkBank w a L W S)
    (mv : DiagramMove w a L W U D₂ Y) (fit : PrivateRead k i c₀ b S U Y Z) (raw : RawAddressData w a Z) :
    ∃ T R Y₃, Grows w a L W S U T R ∧ JointBanks w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ U₀ R ∧
      DiagramMove w a L W R D₂ Y₃ ∧ PrivateRead k i c₀ b T R Y₃ Z ∧
      MarksThrough T R k b ∧ NoMore i T S ∧ BankBelow U R k := by
  obtain ⟨Q,_,lookup⟩ := jointSpace H w a L W k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀
  have solved := fillTargets H trees.nats marks joint.right k bw
    (fun T R => val Q U₀ R ∧ NoMore i T S ∧ BankBelow U R k ∧
      ∃ X, MovedDiagram w a L W R D₂ X ∧ PrivateRead k i c₀ b T R X Z)
    (both (valF 10 11 0) (both (noMoreF 12 1 7) (both (bankBelowF 8 0 9)
      (ex (both (movedDiagramF 4 5 6 7 1 16 0) (privateReadF 10 13 14 15 2 1 0 17))))))
    (push Q (push U₀ (push i (push c₀ (push b (push D₂ fun _ => Z))))))
    (by intros; simp only [andS,exS,valS,noMoreS,bankBelowS,movedDiagramS,privateReadS,push])
    ⟨(lookup U₀ U).mpr joint,fun _ h => h,fun _ _ _ _ => Iff.rfl,Y,mv.acts,fit⟩
  have out := solved (by
    intro T R t bank per pr tw free
    obtain ⟨qr,only',pre,X,act,read⟩ := pr
    have move := act.targetRaw H trees per mv.source
    obtain ⟨G,A,Y₃,step,banks,moved,yes,mark,less,same⟩ :=
      read.step H trees zz tr mid ((lookup _ _).mp qr) away trial ki ia bw bank move raw tw free
    exact ⟨G,A,step,⟨(lookup _ _).mpr banks,fun n gn => only' n (less n gn),
      fun j jk x y => (pre j jk x y).trans (same j jk x y),Y₃,moved.acts,yes⟩,mark⟩)
  obtain ⟨T,R,gr,⟨qr,less,same,X,act,yes⟩,all'⟩ := out
  exact ⟨T,R,X,gr,(lookup _ _).mp qr,act.targetRaw H trees gr.2.1 mv.source,
    yes,all',less,same⟩

end IU4102.Native
