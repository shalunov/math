import IU1636InitialCH
import IU1636Protect
import IU1636GraphNames
import IU1636BooleanPack
import IU1636Successor
import IU1636Numerals
import IU1636Ladders
import IU1636Published

/-! From the precise positive clause of the immutable locked-row API
to the square system of the published §16.3.3. -/
noncomputable section
namespace IU.Model1636
open Cardinal Order DeltaCount EastonGround IU.Root.Ch17.JointGroups

theorem full_nonempty {θ ν : Cardinal.{0}} (g : IU1635.Gates θ ν) (h : ν.IsRegular) :
    Nonempty g.Full := by
  have hv := aleph0_pos.trans_le h.aleph0_le
  let p : IU1635.Prep θ ν :=
    ⟨(LockedRows.empty (hv.trans (lt_succ _)), LockedRows.empty hv),fun _ => Set.Subset.rfl⟩
  let d : IU1635.Data θ ν := ⟨LockedRows.emptyFirstGraph h,∅,by simpa using hv⟩
  exact ⟨⟨(p,d),fun _ _ => Set.mem_univ _,fun _ _ ht => False.elim ht⟩⟩

def CountablePower (B : Type) [CompleteBooleanAlgebra B] : Prop :=
  ∃ f : Labels → ℕ → Labels, ∀ t : ℕ → IU1632.Index B Labels,
    (⨆ i, ⨅ n, (t n).piece (f i n)) = ⊤

def Intermediate (B : Type) [CompleteBooleanAlgebra B] (L : IntervalLadderSystem lam nu) : Prop :=
  FinalPower B ℵ₀ nu ∧ FinalPower B nu theta ∧ FinalPower B lam theta ∧
  CountablePower B ∧ GuessTruth B L ∧ NamedOne B lam

theorem succ_nu : succ nu = lam := by rw [nu,lam,succ_aleph,one_add_one_eq_two]

theorem positive_square
    (gch : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = succ κ)
    {g : IU1635.Gates theta nu} (hc : g.Closed) (hcc : g.CC)
    (hu : IU1635.Universal g.Full (succ nu) g.host) :
    NamedOne (PosetRO g.Full) lam := by
  have hν : ℵ₀ ≤ nu := aleph0_le_aleph _
  have hΛ := hν.trans (Order.le_succ _)
  have bits : BitSquare g.Full (Stage (succ nu)) :=
    ⟨g.host.bit, graph_to_named_table hΛ hu⟩
  have few := countable_palette (ground_continuum gch) (full_closed isRegular_aleph_one hc) bits
  have hP := full_protects_gch isRegular_aleph_one gch hcc
  have all := successor_color_square hν hP few
  exact succ_nu ▸ square_to_name hΛ all

theorem from_positive
    (gch : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = succ κ)
    (hp : IU1635.Positive theta nu) :
    ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (succ nu) g.host ∧ Intermediate (PosetRO g.Full) L := by
  obtain ⟨g,hs,hz,hc,hcc,hu,hpow,hguess⟩ := hp
  have hn := full_nonempty g isRegular_aleph_one
  have hcl := full_closed isRegular_aleph_one hc
  have ch := ground_continuum gch
  have hg : IU1635.Guesses g.Full lam nu (IU1635.ladderSet lam nu) := by
    rw [← succ_nu]
    exact hguess
  obtain ⟨L,hL⟩ := guess_from_positive hg
  have hLam : IU1635.PowerEq g.Full lam theta := by rw [← succ_nu]; exact hpow.2
  exact ⟨g,L,hn,hs,hz,hc,hcc,hu,initial_ch ch hcl,hpow.1,hLam,
    name_countable_power ch hcl,hL,positive_square gch hc hcc hu⟩

/-- Typed input to be supplied by the owner of the locked block. -/
theorem receive_locked
    (gch : ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal) ^ κ = succ κ)
    (producer : ∀ {Λ θ ν : Cardinal.{0}}, IU1635.Hyp Λ θ ν → IU1635.LockedBlock Λ θ ν) :
    ∃ (g : IU1635.Gates theta nu) (L : IntervalLadderSystem lam nu),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (succ nu) g.host ∧ Intermediate (PosetRO g.Full) L :=
  from_positive gch (specialize_locked gch producer).1

#print axioms positive_square
#print axioms from_positive
#print axioms receive_locked
end IU.Model1636
