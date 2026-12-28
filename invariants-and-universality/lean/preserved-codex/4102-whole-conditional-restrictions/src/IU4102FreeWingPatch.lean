import IU4102FreeWingNear
import IU4102SplitReplace
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L W I z o e N X p k i j l c c₃ p₂ q₂ e₂ f r t D Z U A A' D' m n d : V}
variable {priv₀ local₀ : Prop}

/-- Replacement also makes sense for an absent rank, where it is
the identity on the original raw diagram. -/
theorem RawAddressData.installRank (H : ZF V)
    (base : RawAddressData w a A) (incoming : RawAddressData w a D) (i : V) :
    ∃ B, RawAddressData w a B ∧ OffSplit i A B ∧ SameSplit i D B := by
  by_cases ia : i ∈ a
  · obtain ⟨S,is'⟩ := total incoming.family ia
    obtain ⟨B,make⟩ := changeAtExists H base.family i S
    have ch := (make B).mpr rfl
    have fit : EntryFits w i S := ⟨incoming.base _ _ is',
      fun ⟨k,ki⟩ => incoming.successor _ _ _ is' ki,incoming.limit _ _ is'⟩
    have set' := (ch.2 i S).mpr ⟨ia,.inl ⟨rfl,rfl⟩⟩
    exact ⟨B,changeAtTyped base fit ch,fun _ ne => ch.elsewhere base ne,
      fun _ => ⟨fun g => unique incoming.family is' g ▸ set',fun g => unique ch.1 set' g ▸ is'⟩⟩
  exact ⟨A,base,fun _ _ _ => Iff.rfl,fun _ =>
    iff_of_false (fun g => ia (typed incoming.family g).1) (fun g => ia (typed base.family g).1)⟩

/-- The two free arrays can be projected from an arbitrary raw
diagram D while retaining every other row of a separate diagram A. -/
theorem PairSide.patchWing (H : ZF V) (ki : succ k i) (ij : succ i j)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m)
    (rd : RawAddressData w a D) (ra : RawAddressData w a A) :
    ∃ A', RawAddressData w a A' ∧ FreeWing i j c₃ r f t D A' ∧
      ClassBits A' i c₃ p₂ ∧ ExtraBits A' j p₂ q₂ e₂ ∧
      ∀ l, l ≠ i → l ≠ j → ∀ g, val A l g ↔ val A' l g := by
  obtain ⟨U,ru,au,du⟩ := ra.installRank H rd i
  obtain ⟨Z,rz,uz,dz⟩ := ru.installRank H rd j
  obtain ⟨A',ra',free,bits,extra,out⟩ := side.freeWing H ki ij rp tp fi desc rz
  have ne : i ≠ j := by intro eq; subst j; exact noSelfMem H i (succMem ij)
  have same : SameSplit i D Z := fun g => (du g).trans (uz i ne g)
  exact ⟨A',ra',⟨fun m n h => (same.links m n).trans (free.1 m n h),
    fun m n h => (dz.links m n).trans (free.2 m n h)⟩,bits,extra,
    fun l li lj g => (au _ li g).trans ((uz _ lj g).trans (out _ li lj g))⟩

/-- Uniform lifting of a nearby physical generator. The prescribed
radius depends on the representatives and the output length only. -/
theorem PairSide.nearFreeWing (H : ZF V) (hw : omega w)
    (num : PairNumbering w I z o) (bank : ColumnBank w a I z o e N)
    (ki : succ k i) (ij : succ i j)
    (side : PairSide w a L W k i j c₃ p₂ q₂ e₂ priv₀ local₀)
    (rp : Representatives w a L W i p₂ r) (tp : Representatives w a L W j e₂ t)
    (fi : FibreInjection w a L W i f)
    (desc : ∀ u m, val f u m ↔ ∃ b, val q₂ u b ∧ val r b m) (dw : d ∈ w) :
    ∃ b, b ∈ w ∧ ∀ D D' A, RawAddressData w a D → RawAddressData w a D' →
      RawAddressData w a A → ClassBits A i c₃ p₂ → ExtraBits A j p₂ q₂ e₂ →
      FreeWing i j c₃ r f t D A → Near w I z o N b D D' →
      ∃ A', RawAddressData w a A' ∧ FreeWing i j c₃ r f t D' A' ∧
        ClassBits A' i c₃ p₂ ∧ ExtraBits A' j p₂ q₂ e₂ ∧
        (∀ l, l ≠ i → l ≠ j → ∀ g, val A l g ↔ val A' l g) ∧ Near w I z o N d A A' := by
  obtain ⟨b,bw,control⟩ := side.controlFreeWing H hw num bank ki ij rp tp desc dw
  refine ⟨b,bw,?_⟩
  intro D D' A rd rd' ra bits extra free near
  obtain ⟨A',ra',free',bits',extra',out⟩ := side.patchWing H ki ij rp tp fi desc rd' ra
  refine ⟨A',ra',free',bits',extra',out,?_⟩
  intro q l m n x y qd pos mx my
  by_cases active : l = i ∨ l = j
  · exact control _ _ _ _ rd rd' ra ra' bits extra bits' extra' free free' near
      q l m n x y qd pos active mx my
  have eq := out l (fun eq => active (.inl eq)) (fun eq => active (.inr eq))
  cases ra'.cellUnique ((relReplace eq _ _).mp mx) my
  exact ⟨Iff.rfl,fun _ _ => Iff.rfl⟩

#print axioms RawAddressData.installRank
#print axioms PairSide.patchWing
#print axioms PairSide.nearFreeWing
end IU4102.Native
