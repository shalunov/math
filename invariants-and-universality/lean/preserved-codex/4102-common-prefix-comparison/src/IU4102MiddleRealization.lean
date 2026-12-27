import IU4102MiddleData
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

structure MiddleRealization (w a k c₂ D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D : V) : Prop where
  raw : RawAddressData w a D
  before : RawBelow D₂ D k
  outside : ∀ b, b ≠ k → b ≠ i → ∀ f, val D₂ b f ↔ val D b f
  left : SharedData D₀ D k c₃ c₀
  right : SharedData D₁ D k c₄ c₁
  unused : ∀ n, n ∈ w → ¬ Incident c₀ n → ¬ Incident c₁ n → ∀ x, rel D₂ k n x ↔ rel D k n x
  reserve : ∀ n, n ∈ w → Incident c₂ n → ∀ x, rel D₂ k n x ↔ rel D k n x
  bits : i ∈ a → HasMiddleBits w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D
  reserveBits : ∀ n b, n ∈ w → Incident c₂ b → (LinkBit D i n b ↔ LinkBit D₂ i n b)

theorem noBits (raw : RawAddressData w a D) (no : i ∉ a) (n b : V) : ¬ LinkBit D i n b := by
  rintro ⟨_,⟨_,di,_⟩,_⟩
  exact no (typed raw.family di).1

theorem DualPattern.realizeMiddle (H : ZF V) (ka : k ∈ a) (ki : succ k i)
    (pat : DualPattern w a L W k i j c₀ c₁ c₂ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃
      priv₀ priv₁ local₀ local₁ local₂ local₃)
    (l : RawAddressData w a D₀) (r' : RawAddressData w a D₁) (mid : RawAddressData w a D₂) :
    ∃ D, MiddleRealization w a k c₂ D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D := by
  obtain ⟨S,gs,sl,sr,unused⟩ := pat.middleData H ka l r' mid
  obtain ⟨T,gT,read⟩ := middleMask H w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃
  obtain ⟨U,cU⟩ := changeAtExists H mid.family i T
  have cu := (cU U).mpr rfl
  have fit : EntryFits w i T := ⟨fun zi => (zi k (succMem ki)).elim,fun _ => gT,
    fun li => (li.2 ⟨k,ki⟩).elim⟩
  have ru := changeAtTyped mid fit cu
  obtain ⟨D,cD⟩ := changeAtExists H ru.family k S
  have cd := (cD D).mpr rfl
  have rd := changeAtTyped ru gs.fits cd
  have ds := (cd.2 k S).mpr ⟨ka,.inl ⟨rfl,rfl⟩⟩
  have outside (b : V) (bk : b ≠ k) (bi : b ≠ i) (f : V) : val D₂ b f ↔ val D b f :=
    (cu.elsewhere mid bi f).trans (cd.elsewhere ru bk f)
  have strict {x y : V} (xy : x ∈ y) : x ≠ y := fun e' => noSelfMem H y (e' ▸ xy)
  have retain (n : V) (nw : n ∈ w) (n₀ : ¬ Incident c₀ n) (n₁ : ¬ Incident c₁ n)
      (x : V) : rel D₂ k n x ↔ rel D k n x :=
    (unused n nw n₀ n₁ x).trans (rd.readCell ds).symm
  have bits (ia : i ∈ a) : HasMiddleBits w D₀ D₁ D₂ i c₀ c₁ c₃ c₄ p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ D := by
    have dt := (cd.elsewhere ru (strict (succMem ki)).symm T).mp
      ((cu.2 i T).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩)
    intro n b nw bw
    obtain ⟨v,nv⟩ := total gT nw
    refine ⟨?_,fun bit => ⟨v,⟨T,dt,nv⟩,(read n v nv b).mpr ⟨bw,bit⟩⟩⟩
    rintro ⟨u,nu,bu⟩
    exact ((read n v nv b).mp ((unique gT ((rd.readCell dt).mp nu) nv) ▸ bu)).2
  refine ⟨D,rd,fun b bk => outside b (strict bk) (strict ((ki b).mpr (.inl bk))),outside,
    fun m n sh x => (sl m n sh x).trans (rd.readCell ds).symm,
    fun m n sh x => (sr m n sh x).trans (rd.readCell ds).symm,retain,
    fun n nw inc => retain n nw (pat.parts.away₀.reverse.excludes inc)
      (pat.parts.away₁.reverse.excludes inc),bits,?_⟩
  intro n b nw inc
  by_cases ia : i ∈ a
  · exact (bits ia).onReserve pat nw inc
  exact iff_of_false (noBits rd ia n b) (noBits mid ia n b)


end IU4102.Native
