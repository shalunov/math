import IU4102MatchCell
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

def Synchronized (w a I z o N Y Z : V) (P : V → V → Prop) : Prop :=
  ∀ d, d ∈ w → ∃ A B, RawAddressData w a A ∧ RawAddressData w a B ∧
    Near w I z o N d A Y ∧ Near w I z o N d B Z ∧ P A B

theorem Synchronized.shared (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (raw : RawAddressData w a Y) (raw' : RawAddressData w a Z)
    (ka : k ∈ a) (mw : m ∈ w) (nw : n ∈ w)
    (sync : Synchronized w a I z o N Y Z (fun A B => ∀ x, rel A k m x ↔ rel B k n x)) :
    ∀ x, rel Y k m x ↔ rel Z k n x := by
  obtain ⟨p,mp⟩ := raw.cellAt ka mw
  obtain ⟨q,nq⟩ := raw'.cellAt ka nw
  have shape {Y r t : V} (rd : RawAddressData w a Y) (rt : rel Y k r t) :
      CellShape w k t := by
    obtain ⟨f,kf,ft⟩ := rt
    exact (typed (rd.roster kf) ft).2
  have eq : p = q := by
    apply cellDetermined H (shape raw mp) (shape raw' nq)
    intro l lw
    obtain ⟨s,pos⟩ := bank.position H hw num ka mw lw
    obtain ⟨t,pos'⟩ := bank.position H hw num ka nw lw
    obtain ⟨d,dw,sd,td⟩ := twoDigits H hw (pos.extent bank).1 (pos'.extent bank).1
    obtain ⟨A,B,rA,_,left,right',same⟩ := sync d dw
    obtain ⟨v,mv⟩ := rA.cellAt ka mw
    have fst := left _ _ _ _ _ _ sd pos mv mp
    have snd := right' _ _ _ _ _ _ td pos' ((same _).mp mv) nq
    exact ⟨fst.1.symm.trans snd.1,fun lk x => (fst.2 lk x).symm.trans (snd.2 lk x)⟩
  subst q
  exact fun x => ⟨fun mx => raw.cellUnique mp mx ▸ nq,fun nx => raw'.cellUnique nq nx ▸ mp⟩

theorem Synchronized.bits (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (raw : RawAddressData w a Y) (raw' : RawAddressData w a Z)
    (ki : succ k i) (mw : m ∈ w) (nw : n ∈ w) (rw : r ∈ w) (sw : s ∈ w)
    (sync : Synchronized w a I z o N Y Z (fun A B => LinkBit A i m r ↔ LinkBit B i n s)) :
    LinkBit Y i m r ↔ LinkBit Z i n s := by
  by_cases ia : i ∈ a
  · obtain ⟨b,pos⟩ := bank.position H hw num ia mw rw
    obtain ⟨c,pos'⟩ := bank.position H hw num ia nw sw
    obtain ⟨d,dw,bd,cd⟩ := twoDigits H hw (pos.extent bank).1 (pos'.extent bank).1
    obtain ⟨A,B,rA,rB,left,right',same⟩ := sync d dw
    exact (left.keepsLink rA raw bank ki bd pos).symm.trans
      (same.trans (right'.keepsLink rB raw' bank ki cd pos'))
  exact iff_of_false (noBits raw ia _ _) (noBits raw' ia _ _)

theorem Synchronized.map {P Q : V → V → Prop}
    (sync : Synchronized w a I z o N Y Z P) (take : ∀ A B, P A B → Q A B) :
    Synchronized w a I z o N Y Z Q := by
  intro d dw
  obtain ⟨A,B,rA,rB,left,right',good⟩ := sync d dw
  exact ⟨A,B,rA,rB,left,right',take A B good⟩

theorem Synchronized.left {P : V → V → Prop} {Q : V → Prop}
    (sync : Synchronized w a I z o N Y Z P) (take : ∀ A B, P A B → Q A) :
    ∀ d, d ∈ w → ∃ A, RawAddressData w a A ∧ Near w I z o N d A Y ∧ Q A := by
  intro d dw
  obtain ⟨A,B,rA,_,l,_,good⟩ := sync d dw
  exact ⟨A,rA,l,take A B good⟩

theorem Synchronized.right {P : V → V → Prop} {Q : V → Prop}
    (sync : Synchronized w a I z o N Y Z P) (take : ∀ A B, P A B → Q B) :
    ∀ d, d ∈ w → ∃ B, RawAddressData w a B ∧ Near w I z o N d B Z ∧ Q B := by
  intro d dw
  obtain ⟨A,B,_,rB,_,r',good⟩ := sync d dw
  exact ⟨B,rB,r',take A B good⟩


end IU4102.Native
