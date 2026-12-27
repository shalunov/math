import BinaryTruth1639

/-! §16.3.9 (uni:mb:three-levels). The signed preparation has θ = ℵ₄.
The final Boolean algebra is the regular-open algebra of that forcing
times the actual finite-condition Cohen poset with κ⁺ columns. All
three minima, both host classes and all equation names use that algebra.
The sole hypothesis of three_levels is ground GCH. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

open IU.Root

def Stages (g : Gates) : Prop :=
  IU1635.PowerEq g.Full ℵ₀ ℵ₁ ∧
  (∃ f : Tag → ℕ → Tag, ∀ t : ℕ → Index (PosetRO g.Full) Tag,
    (⨆ i, ⨅ n, (t n).piece (f i n)) = ⊤) ∧
  K ^ ℵ₀ = K ∧ Delta ^ ℵ₀ = Delta ∧ Theta ^ K = Theta ∧
  IU1637.cover Delta K K = Delta ∧
  (∀ i : Stage K, Resources (g.Full × Short i) ∧
    ∀ W : ℕ → Cut g.Full i, ∃ A : Table K (Cut g.Full i), atStage W A) ∧
  ∀ V : ℕ → All g.Full, ListOfHosts V

theorem stages (h : GCH.{0}) {g : Gates} (a : First g) : Stages g := by
  let : Nonempty g.Full := a.live
  have hk := second_regular.{0}.1
  have he := ch_power ((h _ le_rfl).trans succ_aleph0)
  have hs := successor_power hk he
  have hc := ground_cover hk
  rw [succ_two] at hs hc
  exact ⟨initial_ch (ground_continuum h) a.fusion,
    name_countable_power (ground_continuum h) a.fusion,he,hs,(parameters h).power,hc,
    fun i => ⟨resources h a i,stage_host h a i⟩,host_list h a⟩

def NamedHosts (g : Gates) : Prop :=
  ∀ V : Name (All g.Full),
    ∃ H : Stage K → Table K (All g.Full), #(Stage K) = Delta ∧
      (∀ j, modelTest (readLaws V) (H j) = ⊤) ∧
      (∀ p : All g.Full, p ⊓ failsTwo K (readLaws V) = ⊥ →
        ∀ D M : Name (All g.Full),
          p ⊓ (groupTest (table K D M) ⊓ lawsAt K V D M) ≤
            ⨆ j, ⨆ Z : Name (All g.Full), arrowTest (table K D M) (H j)
              (fun x y => coeff (Tag × Tag) Z (x,y)))

theorem named_hosts (h : GCH.{0}) {g : Gates} (a : First g) : NamedHosts g := by
  intro V
  obtain ⟨H,hH,_,hm,_,hc⟩ := host_list h a (readLaws V)
  exact ⟨H,hH,hm,fun p he => covers_names.mp (hc p he)⟩

def Calculation (g : Gates) : Prop :=
  let B := All g.Full
  Nontrivial B ∧ IU1635.Preserves (g.Full × Columns) ∧
  K < Delta ∧ Delta < Theta ∧
  ExactPower B NatKey.{0} Delta ∧ ExactPower B (Slot ℵ₁) Theta ∧ ExactPower B Tag Theta ∧
  (∃ L : IntervalLadderSystem K ℵ₁, GuessTruth (PosetRO g.Full) L ∧
    Reflects B L ∧ GuessTruth B L) ∧
  BinaryTruth B ∧ NamedHosts g ∧ ThreeTruth K Delta Theta B ∧ Prices K Delta Theta B

/-- Uniformly for every actual signed witness supplied by the first construction. -/
theorem calculation (h : GCH.{0}) {g : Gates} (a : First g) : Calculation g := by
  obtain ⟨r,p,q⟩ := product_powers h a
  obtain ⟨b,t⟩ := product_truth h a
  exact ⟨completion_nontrivial (a.live.some,IU1637Cohen.blank le_rfl),
    product_preserves h a,second_lt_third,delta_lt,r,p,q,product_ladders h a,
    binary_truth h a,named_hosts h a,t,b⟩

/-- The Boolean relative-consistency form of the printed corollary. -/
theorem three_levels (h : GCH.{0}) :
    IU1635.Preparation.{0} (ℵ_ 2) (ℵ_ 4) ℵ₁ ∧
    ∃ g : Gates, First g ∧ Stages g ∧ Calculation g := by
  obtain ⟨g,a⟩ := signed_first h
  exact ⟨(signed_preparation h).1,g,a,stages h a,calculation h a⟩

end IU1639.NamedGroup.Successive
