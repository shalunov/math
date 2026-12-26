import J821Category

open IU16410 IU823FO IU821FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500

def characteristic (M : Model.{u}) (A x y : M.obj) : Prop :=
  M.sub x M.omega ∧ M.sub y M.omega ∧ (M.mem x A ↔ M.mem (0 : N M).v y)

theorem dCharacteristic (A : M.obj) :
    D (base M) (fun z => ∃ x y, z = M.ordered x y ∧ characteristic M A x y) := by
  unfold characteristic Sets.sub
  jl

def realPairBound (M : Model.{u}) :=
  M.power (M.power (M.power M.omega))

theorem char_pair_mem {x y : M.obj} (hx : M.sub x M.omega) (hy : M.sub y M.omega) :
    M.mem (M.ordered x y) (realPairBound M) := by
  apply (M.power_spec _ _).mpr
  intro t ht
  rcases (M.pair_spec _ _ _).mp ht with rfl | rfl <;>
    apply (M.power_spec _ _).mpr <;> intro z hz <;>
    rcases (M.pair_spec _ _ _).mp hz with rfl | rfl <;>
    exact (M.power_spec _ _).mpr (by assumption)

def charZero (M : Model.{u}) : Real M :=
  ⟨M.empty,fun x h => (M.empty_spec x h).elim⟩

def charOne (M : Model.{u}) : Real M :=
  ⟨M.singleton (0 : N M).v,fun x h => by
    have e := (M.pair_spec _ _ _).mp h
    exact (e.elim id id).symm ▸ (0 : N M).ok⟩

theorem char_zero (M : Model.{u}) : ¬ M.mem (0 : N M).v (charZero M).v :=
  M.empty_spec _

theorem char_one (M : Model.{u}) : M.mem (0 : N M).v (charOne M).v :=
  (M.pair_spec _ _ _).mpr (.inl rfl)

/-- Reuse actual arbitrary-model selection strategies, not a second
Banach–Mazur analysis. The open row and dense-open bank are model reals. -/
theorem internal_characteristic_open (ad : AD M) (A : M.obj) :
    ∃ U D : Real M, Dense D ∧
      ∀ a : Real M, AllOpen D a → (M.mem a.v A ↔ OpenAt U (0 : N M) a) := by
  obtain ⟨R,re⟩ := sep (realPairBound M) (dCharacteristic A)
  have spec (a b : Real M) : Rel R a b ↔ (M.mem a.v A ↔ M.mem (0 : N M).v b.v) := by
    change M.mem (M.ordered a.v b.v) R ↔ _
    rw [re]
    constructor
    · rintro ⟨_,x,y,ex,hx⟩
      obtain ⟨rfl,rfl⟩ := op_inj ex
      exact hx.2.2
    · intro h
      exact ⟨char_pair_mem a.sub b.sub,a.v,b.v,rfl,a.sub,b.sub,h⟩
  have total : Total M R := by
    intro a
    by_cases h : M.mem a.v A
    · exact ⟨charOne M,(spec _ _).mpr ⟨fun _ => char_one M,fun _ => h⟩⟩
    · exact ⟨charZero M,(spec _ _).mpr ⟨fun he => (h he).elim,fun he => (char_zero M he).elim⟩⟩
  obtain ⟨s,hs,win⟩ := cat_strategy ad total
  obtain ⟨B,hd,hb⟩ := (both_banks hs).2
  obtain ⟨U,hu⟩ := code_yes hs
  refine ⟨U,B,hd,fun a ha => ?_⟩
  have good : Good s a := hb a ha
  have w := win _ _ (left_in hs a) (right_in hs a) (follows_II hs a)
  rw [reads_input hs good] at w
  have v := (spec a (answer s a)).mp w
  exact v.trans ((bit_one.symm).trans ((hu a good 0).symm))

end IU311Internal

#print axioms IU311Internal.internal_characteristic_open
