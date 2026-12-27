import IU4102JointMoves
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

def Respects (i U₀ U₁ : V) (part : V → V → Prop) : Prop :=
  ∀ m n r b, rel U₀ i m n → rel U₁ i r b → (part m r ↔ part n b)

structure JointBanks (w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁ : V) : Prop where
  left : TreeAction w a L W U₀
  right : TreeAction w a L W U₁
  prefixBank : BankBelow U₀ U₁ k
  common : Respects k U₀ U₁ (SharedIndex c₀ c₁)
  common₀ : Respects k U₀ U₀ (SharedIndex c₀ c₀)
  common₁ : Respects k U₁ U₁ (SharedIndex c₁ c₁)
  group₀ : Respects i U₀ U₀ (InGroup p₀)
  group₁ : Respects i U₁ U₁ (InGroup p₁)
  members : Respects i U₀ U₁ (MemberPair p₀ p₁ q₀ q₁)
  members₀ : Respects i U₀ U₀ (MemberPair p₀ p₀ q₀ q₀)
  members₁ : Respects i U₁ U₁ (MemberPair p₁ p₁ q₁ q₁)
  extra₀ : Respects j U₀ U₀ (InGroup e₀)
  extra₁ : Respects j U₁ U₁ (InGroup e₁)

theorem Respects.inverse {part : V → V → Prop} (same : Respects i U₀ U₁ part)
    (r : ∀ i m n, rel U₂ i m n ↔ rel U₀ i n m)
    (s : ∀ i m n, rel U₃ i m n ↔ rel U₁ i n m) : Respects i U₂ U₃ part :=
  fun m n x y mn xy => (same n m y x ((r i m n).mp mn) ((s i x y).mp xy)).symm

theorem JointBanks.inverse (H : ZF V) (pair' : JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₀ U₁) :
    ∃ U₂ U₃, JointBanks w a L W k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ U₂ U₃ ∧
      (∀ i m n, rel U₂ i m n ↔ rel U₀ i n m) ∧ (∀ i m n, rel U₃ i m n ↔ rel U₁ i n m) := by
  obtain ⟨U₂,l,r⟩ := pair'.left.inverse H
  obtain ⟨U₃,h,s⟩ := pair'.right.inverse H
  exact ⟨U₂,U₃,⟨l,h,fun t tk m n =>
      (r t m n).trans ((pair'.prefixBank t tk n m).trans (s t m n).symm),
    pair'.common.inverse r s,pair'.common₀.inverse r r,pair'.common₁.inverse s s,
    pair'.group₀.inverse r r,pair'.group₁.inverse s s,
    pair'.members.inverse r s,pair'.members₀.inverse r r,pair'.members₁.inverse s s,
    pair'.extra₀.inverse r r,pair'.extra₁.inverse s s⟩,r,s⟩

theorem DiagramMove.within (H : ZF V) (ha : ord a) (u : DiagramMove w a L W U D T)
    {rows cols : V → V → Prop} (ki : succ k i)
    (dr : Respects i U U rows) (dc : Respects k U U cols)
    (tr : ∀ m n, rows m n → m ∈ w ∧ n ∈ w)
    (tc : ∀ m, cols m m → m ∈ w)
    (ok : ∀ m n l, rows m n → cols l l → (LinkBit D i m l ↔ LinkBit D i n l)) :
    ∀ m n l, rows m n → cols l l → (LinkBit T i m l ↔ LinkBit T i n l) := by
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


end IU4102.Native
