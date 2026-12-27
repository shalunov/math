import ThreeLevelsAdd1639
import IU1636GraphNames
import IU1636BooleanPack
import IU1636Successor
import IU1636Numerals
import IU1636Protect
import IU1636InitialCH
import IU1636Ladders

/-! The first forcing has θ = ℵ₄ throughout. Its named color square
is constructed from the actual graph of that forcing. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
open Cardinal IU.Root.Packing IU.Root.Ch17.JointGroups IU.Root.Ch17.JointGroups.Boundary
open scoped commutatorElement
open EastonBV EastonBV.Name IU1632 EastonGround IU.Model1636
namespace IU1639.NamedGroup.Successive
open Middle

abbrev K := (ℵ_ 2 : Cardinal.{0})
abbrev Theta := (ℵ_ 4 : Cardinal.{0})
abbrev Gates := IU1635.Gates Theta (ℵ_ 1)

theorem parameters (h : GCH.{0}) : IU1635.Hyp K Theta ℵ₁ := by
  have hk := second_regular.{0}.1.trans second_lt_third.le
  have h34 : (2 : Cardinal.{0}) ^ (ℵ_ 3) = ℵ_ 4 := (h _ hk).trans succ_three
  refine ⟨h,isRegular_aleph_one,succ_one.symm,second_lt_fourth,?_⟩
  unfold Theta K
  rw [← h34,← power_mul,Cardinal.mul_eq_left hk second_lt_third.le
    (Cardinal.one_le_iff_ne_zero.mp (one_le_aleph0.trans second_regular.1))]

structure First (g : Gates) : Prop where
  live : Nonempty g.Full
  signed : g.Signed
  size : g.Size
  closed : g.Closed
  cc : g.CC
  universal : IU1635.Universal g.Full (Order.succ ℵ₁) g.host
  powers : IU1635.Powers g.Full K Theta ℵ₁
  guesses : IU1635.Guesses g.Full K ℵ₁ (IU1635.ladderSet K ℵ₁)
  fusion : SparseSpectrum.ClosedBelow ℵ₁ g.Full
  bound : #g.Full ≤ Theta
  chain : IU1635.CC g.Full K
  painted : ColorSquare g.Full (Slot K) (Slot K)

theorem signed_first (h : GCH.{0}) : ∃ g : Gates, First g := by
  obtain ⟨g,hs,hz,hc,hcc,hu,hpow,hguess⟩ := (signed_preparation h).2
  have hcl := full_closed isRegular_aleph_one hc
  have hn : Nonempty g.Full := by
    have he : IsEmpty (Ordinal.ToType (0 : Ordinal.{0})) := mk_eq_zero_iff.mp (by simp)
    obtain ⟨p,_⟩ := hcl 0 (by simp)
      (fun i => isEmptyElim i)
      (fun i => isEmptyElim i)
    exact ⟨p⟩
  have hp : IU1635.Hyp (Order.succ ℵ₁) Theta ℵ₁ := by
    rw [succ_one]
    exact parameters h
  refine ⟨g,hn,hs,hz,hc,hcc,hu,hpow,hguess,hcl,g.full_bound hp,?_,?_⟩
  · unfold K
    rw [← succ_one]
    exact IU1635.Gates.combined_cc hp hcc
  have bits : BitSquare g.Full (Slot (Order.succ ℵ₁)) :=
    ⟨g.host.bit,graph_to_named_table (aleph0_le_aleph 1 |>.trans (Order.le_succ _)) hu⟩
  have palette := countable_palette (ground_continuum h) hcl bits
  have whole := successor_color_square aleph0_lt_aleph_one.le
    (full_protects_gch isRegular_aleph_one h hcc) palette
  unfold K
  rw [← succ_one]
  exact whole

end IU1639.NamedGroup.Successive
