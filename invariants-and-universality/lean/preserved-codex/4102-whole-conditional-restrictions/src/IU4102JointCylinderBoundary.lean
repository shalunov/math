import IU4102JointCylinderEdit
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

theorem DigitAt.trans (one : DigitAt k n x y) (two : DigitAt k n y z) : DigitAt k n x z :=
  ⟨one.1.trans two.1,fun lk v => (one.2 lk v).trans (two.2 lk v)⟩

def FiniteBlock (w I z o N k i j d l : V) : Prop :=
  ∀ m n t, m ∈ d → n ∈ d →
    (IncidentSlot w I z o N k i m n t ∨ IncidentSlot w I z o N i j m n t) → t ∈ l

theorem finiteBlock (H : ZF V) (hw : omega w) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N) (k i j : V) (dw : d ∈ w) :
    ∃ l, l ∈ w ∧ FiniteBlock w I z o N k i j d l := by
  obtain ⟨p,pw,one⟩ := bandBound H hw num bank k i dw dw
  obtain ⟨q,qw,two⟩ := bandBound H hw num bank i j dw dw
  obtain ⟨l,lw,pl,ql⟩ := jointLength H hw pw qw
  exact ⟨l,lw,fun m n t md nd h => h.elim (fun s => pl _ (one m n t md nd s))
    (fun s => ql _ (two m n t md nd s))⟩

theorem TruncateAt.boundary (H : ZF V) (trees : AddressTrees w a L W) (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ij : succ i j) (ia : i ∈ a) (bw : b ∈ w) (dw : d ∈ w)
    (mv : DiagramMove w a L W U D₂ Y) (raw : RawAddressData w a Z)
    (edit : TruncateAt w a k i j h Y Z T)
    (free : ∀ t, MarkedTarget S U k t → t ∈ d)
    (next : ∀ t, MarkedTarget S U i t → t ∈ d) (hd : sub h d)
    (bound : FiniteBlock w I z o N k i j d l) (near : Near w I z o N l Y Z) :
    PrivateRead k i c₀ b S U Y T ∧ OldUpper i j b S U Y T := by
  have hw := trees.nats
  have ka := trees.height.1 _ ia _ (succMem ki)
  have subw := (omegaOrd H hw).1 d dw
  obtain ⟨rt,high,low,links,up,down⟩ := edit
  constructor
  · intro m t sm mt _ _
    have td := free t ⟨m,sm,mt⟩
    have tw := subw _ td
    constructor
    · intro x y tx ty
      have use' : ∀ n, n ∈ b → DigitAt k n x y := by
        intro n nb
        by_cases nh : n ∈ h
        · obtain ⟨p,tp⟩ := raw.cellAt ka tw
          obtain ⟨r,pos⟩ := bank.position H hw num ka tw (subw _ (hd _ nh))
          have one : DigitAt k n x p :=
            near _ _ _ _ _ _ (bound _ _ _ td (hd _ nh) (.inl (.inl pos))) pos tx tp
          exact one.trans (low _ _ _ _ tw nh tp ty)
        exact high _ _ _ _ tw ((omegaOrd H hw).1 _ bw _ nb) tx ty nh
      exact ⟨fun _ nb => (use' _ nb).1,fun lk _ v nb => (use' _ nb).2 lk v⟩
    intro n r sn nr
    have rd := next r ⟨n,sn,nr⟩
    obtain ⟨q,pos⟩ := bank.position H hw num ia (subw _ rd) tw
    exact (near.keepsLink mv.target raw bank ki (bound _ _ _ rd td (.inr (.inl pos))) pos).trans
      (links _ _ (subw _ rd) tw)
  intro n r sn nr t tb
  have rd := next r ⟨n,sn,nr⟩
  have rw := subw _ rd
  have tw := (omegaOrd H hw).1 _ bw _ tb
  by_cases th : t ∈ h
  · by_cases ja : j ∈ a
    · obtain ⟨q,pos⟩ := bank.position H hw num ja tw rw
      exact (near.keepsLink mv.target raw bank ij (bound _ _ _ rd (hd _ th) (.inr (.inr pos))) pos).trans
        (down _ _ th rw)
    exact iff_of_false (fun ⟨_,⟨_,jf,_⟩,_⟩ => ja (typed mv.target.family jf).1)
      (fun ⟨_,⟨_,jf,_⟩,_⟩ => ja (typed rt.family jf).1)
  exact up _ _ tw rw th

end IU4102.Native
