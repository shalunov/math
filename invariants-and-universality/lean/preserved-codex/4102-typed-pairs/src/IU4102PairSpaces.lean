import IU4102PairConstraints
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}

def TypedPair (k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D D' : V) : Prop :=
  RawBelow D D' k ∧ SharedData D D' k c₀ c₁ ∧
    ClassBits D i c₀ p₀ ∧ ClassBits D' i c₁ p₁ ∧
    CrossBits D D' i c₀ c₁ p₀ p₁ q₀ q₁ ∧
    ExtraBits D j p₀ q₀ e₀ ∧ ExtraBits D' j p₁ q₁ e₁

def typedPairF (k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D D' : Nat) : F :=
  both (rawBelowF D D' k) (both (sharedDataF D D' k c₀ c₁)
    (both (classBitsF D i c₀ p₀) (both (classBitsF D' i c₁ p₁)
      (both (crossBitsF D D' i c₀ c₁ p₀ p₁ q₀ q₁)
        (both (extraBitsF D j p₀ q₀ e₀) (extraBitsF D' j p₁ q₁ e₁))))))

theorem typedPairS (s : Nat → V) (k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D D' : Nat) :
    sat (typedPairF k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ D D') s ↔
      TypedPair (s k) (s i) (s j) (s c₀) (s c₁) (s p₀) (s p₁) (s q₀) (s q₁) (s e₀) (s e₁) (s D) (s D') := by
  simp only [typedPairF,TypedPair,andS,rawBelowS,sharedDataS,classBitsS,crossBitsS,extraBitsS]


def RawPairSpace (X T : V) (spec : V → V → Prop) : Prop :=
  (∀ p, p ∈ T → ∃ x y, pair p x y) ∧
    ∀ x y, val T x y ↔ x ∈ X ∧ y ∈ X ∧ spec x y

theorem rawPairSpace (H : ZF V) (X : V) (spec : V → V → Prop)
    (p : F) (s : Nat → V)
    (read : ∀ x y t, sat p (push y (push x (push t (push X s)))) ↔ spec x y) :
    ∃ T, RawPairSpace X T spec := by
  obtain ⟨Z,bound⟩ := pairBound H X X
  obtain ⟨T,code⟩ := sep H Z (fun t => ∃ x y, pair t x y ∧ x ∈ X ∧ y ∈ X ∧ spec x y)
    (ex (ex (both (pairF 2 1 0) (both (.mem 1 3) (both (.mem 0 3) p))))) (push X s)
    (by
      intro t
      simp only [exS,andS,pairS,sat,read,push])
  refine ⟨T,?_,?_⟩
  · intro t ht
    obtain ⟨_,x,y,xy,_⟩ := (code t).mp ht
    exact ⟨x,y,xy⟩
  · intro x y
    constructor
    · rintro ⟨t,ht,xy⟩
      obtain ⟨_,x',y',xy',ok⟩ := (code t).mp ht
      obtain ⟨ex',ey⟩ := pairInj xy' xy
      subst x'; subst y'
      exact ok
    · intro ok
      obtain ⟨t,xy⟩ := pairExists H x y
      exact ⟨t,(code t).mpr ⟨bound x y t ok.1 ok.2.1 xy,x,y,xy,ok⟩,xy⟩

theorem independentSpace (H : ZF V) (X k : V) :
    ∃ T, RawPairSpace X T (fun D D' => RawBelow D D' k) :=
  rawPairSpace H X _ (rawBelowF 1 0 4) (fun _ => k)
    (by intros; simp only [rawBelowS,push])

theorem typedSpace (H : ZF V) (X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ : V) :
    ∃ T, RawPairSpace X T (TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁) :=
  rawPairSpace H X _ (typedPairF 4 5 6 7 8 9 10 11 12 13 14 1 0)
    (push k (push i (push j (push c₀ (push c₁ (push p₀ (push p₁ (push q₀ (push q₁ (push e₀ (fun _ => e₁))))))))))) (by intros; simp only [typedPairS,push])

theorem AddressTrees.pairSpaces (H : ZF V) (trees : AddressTrees w a L W)
    (ad : AD w) (X k : V) (priv₀ priv₁ local₀ local₁ : Prop) (split : priv₀ ∨ priv₁) :
    ∃ i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁ T T',
      succ k i ∧ succ i j ∧ (priv₀ ∨ priv₁) ∧
      PairSide w a L W k i j c₀ p₀ q₀ e₀ priv₀ local₀ ∧
      PairSide w a L W k i j c₁ p₁ q₁ e₁ priv₁ local₁ ∧
      RawPairSpace X T (TypedPair k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁) ∧
      RawPairSpace X T' (fun D D' => RawBelow D D' k) := by
  obtain ⟨i,ki⟩ := adjunction H k k
  obtain ⟨j,ij⟩ := adjunction H i i
  obtain ⟨c₀,p₀,q₀,e₀,l⟩ := trees.pairSide H ad k i j priv₀ local₀
  obtain ⟨c₁,p₁,q₁,e₁,r⟩ := trees.pairSide H ad k i j priv₁ local₁
  obtain ⟨T,space⟩ := typedSpace H X k i j c₀ c₁ p₀ p₁ q₀ q₁ e₀ e₁
  obtain ⟨T',ind⟩ := independentSpace H X k
  exact ⟨i,j,c₀,c₁,p₀,p₁,q₀,q₁,e₀,e₁,T,T',ki,ij,split,l,r,space,ind⟩


end IU4102.Native
