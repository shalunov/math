import IU4102FreeWingNear
import IU4102FreeCentre
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W k i j l c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ r f t D T A B D₀ D₂ D₀' D₂' : V}
variable {priv₀ local₀ local₂ : Prop}

/-- The common generator fixes the two successor rows of the wing.
The middle mask then fixes the incident links of the centre. -/
theorem FreeWing.protected (H : ZF V)
    (ki : succ k i) (ij : succ i j) (jl : succ j l)
    (wing : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (mid : PairSide w a L W k i j c₀ p₀ q₀ e₀ True local₂)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (rd : RawAddressData w a D₀) (ra : RawAddressData w a A)
    (bits : ClassBits D₀ i c₃ p₂) (top : ExtraBits D₀ j p₂ q₂ e₂)
    (pair' : TypedPair k i j c₃ c₀ p₂ p₀ q₂ q₀ e₂ e₀ A B)
    (actual : FreeWing i j c₃ r f t D D₀) (tested : FreeWing i j c₃ r f t D A)
    (centre : FreeCentre i c₀ p₀ q₀ T B)
    (mask : ∀ m n, m ∈ w → Incident c₀ n →
      (LinkBit D₂ i m n ↔ WingBit D₀ T i c₃ c₀ p₂ p₀ q₂ q₀ m n))
    (pre₀ : RawBelow D₀ A k) (pre₂ : RawBelow D₂ A k) :
    Protected w k i l c₀ D₀ D₂ A B := by
  obtain ⟨one,two⟩ := actual.unique H wing rp tp desc rd ra bits top pair'.2.2.1
    pair'.2.2.2.2.2.1 tested
  have il := (jl i).mpr (.inl (succMem ij))
  refine centre.protectFromWingBits H ki il wing mid pair' mask ?_
    (fun r rk g => (pre₂ r rk g).trans (pair'.1 r rk g))
  intro r rl ne
  rcases (jl r).mp rl with rj|rfl
  · rcases (ij r).mp rj with ri|rfl
    · exact pre₀ r (((ki r).mp ri).resolve_right ne)
    exact one
  exact two

theorem FreeWing.through (free : FreeWing i j c₃ r f t D D₀)
    (same : ThroughRows k i j D₀ D₀') : FreeWing i j c₃ r f t D D₀' :=
  ⟨fun m n h => (free.1 m n h).trans (same.link i (.inr (.inl rfl)) m n),
    fun m n h => (free.2 m n h).trans (same.link j (.inr (.inr rfl)) m n)⟩

/-- The tail preserves the three named rows even if the second
successor lies outside the height of the diagrams. -/
theorem RawAfter.throughRows (H : ZF V) (ki : succ k i) (ij : succ i j)
    (rd : RawAddressData w a D₀) (rd' : RawAddressData w a D₀')
    (post : RawAfter a D₀ D₀' k) : ThroughRows k i j D₀ D₀' := by
  intro b row'
  by_cases ba : b ∈ a
  · apply post b ba
    rcases row' with rfl|rfl|rfl
    · exact noSelfMem H _
    · exact asymm H (succMem ki)
    exact asymm H ((ij _).mpr (.inl (succMem ki)))
  exact fun _ => iff_of_false (fun h => ba (typed rd.family h).1)
    (fun h => ba (typed rd'.family h).1)

theorem FreeWing.afterTarget (H : ZF V) (ki : succ k i) (ij : succ i j)
    (rd : RawAddressData w a D₀) (rd' : RawAddressData w a D₀')
    (post : RawAfter a D₀ D₀' k) (free : FreeWing i j c₃ r f t D D₀) :
    FreeWing i j c₃ r f t D D₀' :=
  free.through (post.throughRows H ki ij rd rd')

theorem WingBit.through (same : ThroughRows k i j D₀ D₀') (m n : V) :
    WingBit D₀ T i c₃ c₀ p₂ p₀ q₂ q₀ m n ↔ WingBit D₀' T i c₃ c₀ p₂ p₀ q₂ q₀ m n := by
  simp only [WingBit,same.link i (.inr (.inl rfl))]

theorem WingBit.transfer (H : ZF V) (ki : succ k i) (ia : i ∈ a)
    (same : ThroughRows k i j D₀ D₀') (post : RawAfter a D₂ D₂' k) (m n : V) :
    WingBit D₀ D₂ i c₃ c₀ p₂ p₀ q₂ q₀ m n ↔ WingBit D₀' D₂' i c₃ c₀ p₂ p₀ q₂ q₀ m n := by
  have centre : SameSplit i D₂ D₂' := post i ia (asymm H (succMem ki))
  simp only [WingBit,same.link i (.inr (.inl rfl)),centre.links]

theorem ThroughRows.transportWingBits (H : ZF V) (ki : succ k i) (ia : i ∈ a)
    (same : ThroughRows k i j D₀ D₀') (post : RawAfter a D₂ D₂' k)
    (mask : ∀ m n, m ∈ w → Incident c₀ n →
      (LinkBit D₂ i m n ↔ WingBit D₀ T i c₃ c₀ p₂ p₀ q₂ q₀ m n)) :
    ∀ m n, m ∈ w → Incident c₀ n →
      (LinkBit D₂' i m n ↔ WingBit D₀' T i c₃ c₀ p₂ p₀ q₂ q₀ m n) := by
  have centre : SameSplit i D₂ D₂' := post i ia (asymm H (succMem ki))
  exact fun m n mw inc => (centre.links m n).symm.trans
    ((mask m n mw inc).trans (WingBit.through same m n))

#print axioms FreeWing.protected
#print axioms FreeWing.through
#print axioms RawAfter.throughRows
#print axioms FreeWing.afterTarget
#print axioms WingBit.through
#print axioms WingBit.transfer
#print axioms ThroughRows.transportWingBits
end IU4102.Native
