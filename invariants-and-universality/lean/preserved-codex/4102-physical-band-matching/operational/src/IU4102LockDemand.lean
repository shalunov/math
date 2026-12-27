import IU4102LockTrace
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



def TraceDemand (w I z o i c p₄ j x : V) : Prop :=
  ∀ m n, PairNumber I z o j m n → m ≠ n →
    ∀ D, val p₄ x D → TraceSplit w i c D m n

def traceDemandF (w I z o i c p₄ j x : Nat) : F :=
  .all (.all (.imp
    (ex (both (valF (I+3) 0 (j+3)) (both (valF 0 (z+3) 2) (valF 0 (o+3) 1))))
    (.imp (.imp (.eq 1 0) .bot)
      (.all (.imp (valF (p₄+3) (x+3) 0) (ex (both (.mem 0 (w+4))
        (both (incidentF (c+4) 0) (both (linkBitF 1 (i+4) 3 0)
          (.imp (linkBitF 1 (i+4) 2 0) .bot))))))))))

theorem traceDemandS (env : Nat → V) (w I z o i c p₄ j x : Nat) :
    sat (traceDemandF w I z o i c p₄ j x) env ↔
      TraceDemand (env w) (env I) (env z) (env o) (env i) (env c) (env p₄) (env j) (env x) := by
  simp only [traceDemandF,TraceDemand,PairNumber,TraceSplit,sat,Ne,Not,exS,andS,
    valS,incidentS,linkBitS,push]

theorem Near.keepsLink (from' : RawAddressData w a D) (to' : RawAddressData w a Y)
    (near : Near w I z o N b D Y) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (jb : j ∈ b) (pos : CellPosition w I z o N j i m n) :
    LinkBit D i m n ↔ LinkBit Y i m n := by
  obtain ⟨_,ia,mw,_⟩ := pos.extent bank
  obtain ⟨x,mx⟩ := from'.cellAt ia mw
  obtain ⟨y,my'⟩ := to'.cellAt ia mw
  have eq := (succBit ki x n).symm.trans
    ((near _ _ _ _ _ _ jb pos mx my').1.trans (succBit ki y n))
  constructor
  · rintro ⟨r,mr,nr⟩
    exact ⟨y,my',eq.mp (from'.cellUnique mr mx ▸ nr)⟩
  rintro ⟨r,mr,nr⟩
  exact ⟨x,mx,eq.mpr (to'.cellUnique mr my' ▸ nr)⟩

theorem TraceSplit.window (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (bank : ColumnBank w a I z o e N) (ki : succ k i) (ia : i ∈ a)
    (mw : m ∈ w) (nw : n ∈ w) (raw : RawAddressData w a D)
    (witness : TraceSplit w i c D m n) :
    ∃ b, b ∈ w ∧ ∀ Y, RawAddressData w a Y → Near w I z o N b D Y → TraceSplit w i c Y m n := by
  obtain ⟨l,lw,inc,yes,no⟩ := witness
  obtain ⟨r,pos⟩ := bank.position H hw num ia mw lw
  obtain ⟨s,pos'⟩ := bank.position H hw num ia nw lw
  obtain ⟨t,tw,rt⟩ := hw.1.2 _ (pos.extent bank).1
  obtain ⟨u,uw,su⟩ := hw.1.2 _ (pos'.extent bank).1
  obtain ⟨b,bw,tb,ub⟩ := jointLength H hw tw uw
  exact ⟨b,bw,fun _ raw' near => ⟨l,lw,inc,
    (near.keepsLink raw raw' bank ki (tb _ (succMem rt)) pos).mp yes,
    fun bad => no ((near.keepsLink raw raw' bank ki (ub _ (succMem su)) pos').mpr bad)⟩⟩

theorem TraceDistinct.demands (pair' : RawChart w X p₄ p₅) (num : PairNumbering w I z o)
    (rx : val p₄ r D) :
    TraceDistinct w i c D ↔ ∀ j, j ∈ w → TraceDemand w I z o i c p₄ j r := by
  constructor
  · intro sep' j jw m n pairN ne Y ry
    obtain ⟨m',n',mw,nw,dec⟩ := num.decode j jw
    obtain ⟨rfl,rfl⟩ := num.unique _ _ _ _ _ pairN dec
    cases unique pair'.1 rx ry
    exact sep' _ _ mw nw ne
  intro all' m n mw nw ne
  obtain ⟨j,jw,num'⟩ := num.encode m n mw nw
  exact all' j jw m n num' ne D rx


end IU4102.Native
