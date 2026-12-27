import RelativeChain1636
import RawSize1636
import MixedRows1636

/-! The forcing calculation and mixed-guest towers on the same
product. A tower of length θ alone gives no singleton universal host.
There is no ground specialization of this result to Coexistence. -/
noncomputable section
namespace IU.Model1636.Mixed
open Steps Cardinal EastonGround IU1631 IU1632 IU1633 IU1645 DeltaCount EastonBV
open IU.Root.Ch17.JointGroups LockedRows
variable {g : IU1635.Gates theta nu} {L : Hosts.Ladder} {F : Table g.Full} {e : Roster}
local notation "A" => PosetRO (Pair F e)

structure Calculation {g : IU1635.Gates theta nu} (L : Hosts.Ladder)
    (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))) : Prop where
  before : Intermediate (PosetRO g.Full) L
  before_power : NamedThetaPower (PosetRO g.Full)
  before_protects : IU1635.RegularProtection g.Full
  table : Wins F
  roster : Function.Surjective e
  ccc : RelativeCCC F e
  dense : ∃ d : Labels → PosetRO (Pair F e), ∀ u, RelativeDense u d
  minimum : ∀ {I : Type} {u : PosetRO g.Full}, u ≠ ⊥ →
    ∀ d : I → PosetRO (Pair F e), RelativeDense u d → lam ≤ #I
  nontrivial : Nontrivial (PosetRO (Pair F e))
  preserves : IU1635.Preserves (Pair F e)
  protects : ∀ {ρ κ : Cardinal.{0}}, κ.IsRegular → ℵ₀ < κ → ρ < κ →
    Protects (Pair F e) (Stage κ) ρ
  chain : IU1635.CC (Pair F e) lam
  size : #(Pair F e) ≤ theta
  power : NamedThetaPower (PosetRO (Pair F e))
  model : ModelData (PosetRO (Pair F e)) L W
  raw : #(PosetRO (Pair F e)) = theta ∧ #(Val (PosetRO (Pair F e)) lam) = theta ∧
    ¬ #(PosetRO (Pair F e)) ≤ lam ∧ ¬ #(Val (PosetRO (Pair F e)) lam) = lam
  rows : Rows L W
  no_evaluation : ¬ ∃ v : PosetRO (Pair F e) → Prop, ¬ v ⊥ ∧ (∀ b, v bᶜ ↔ ¬ v b) ∧
      (∀ f : ℕ → PosetRO (Pair F e), (∀ n, v (f n)) → v (⨅ n, f n))

theorem on_product (gch : GroundGCH) (hc : g.Closed) (hcc : g.CC)
    (hi : Intermediate (PosetRO g.Full) L) (hw : Wins F) (he : Function.Surjective e)
    (nt : Nontrivial A) (hp : IU1635.Preserves (Pair F e))
    (hchain : IU1635.CC (Pair F e) lam) (hs : #(Pair F e) ≤ theta)
    {W : Name A} (ht : Hosts.Ternary.Model L W) : Calculation L F e W := by
  have h := locked_hyp gch
  have hh : IU1635.Hyp (Order.succ nu) theta nu := by rw [succ_nu]; exact h
  have hcl := full_closed isRegular_aleph_one hc
  have hb : IU1635.RegularProtection g.Full := base_protection gch hc hcc
  have hcc' : IU1635.CC g.Full lam :=
    Eq.mp (congrArg (IU1635.CC g.Full) succ_nu) (IU1635.Gates.combined_cc hh hcc)
  have hd := ht.previous.previous.data
  have hro := IU1635.ro_size h hs hchain
  exact ⟨hi,named_theta_power h (IU1635.Gates.full_bound g hh) hcc',hb,
    hw,he,relative_ccc hcl F e,relative_upper F he,
    fun hu _ hden => relative_lower hb hu hden,nt,hp,
    fun hr hu hρ => transfer_protects hr hu hcl (hb hr hρ),hchain,hs,
    named_theta_power h hs hchain,hd,raw_sizes gch hro hd.powerNu,rows h hro ht,
    Steps.no_evaluation F e⟩

/-- The ground hypothesis is the sole input. No external continuum
equation or host conclusion is assumed. -/
theorem successive_mixed (gch : GroundGCH) :
    nu = ℵ_ 1 ∧ lam = ℵ_ 2 ∧ theta = ℵ_ 3 ∧
    nu.IsRegular ∧ lam.IsRegular ∧ theta.IsRegular ∧
    Cardinal.continuum = nu ∧ lam ^ ℵ₀ = lam ∧ theta ^ lam = theta ∧
    ∃ (g : IU1635.Gates theta nu) (L : Hosts.Ladder),
      Nonempty g.Full ∧ g.Signed ∧ g.Size ∧ g.Closed ∧ g.CC ∧
      IU1635.Universal g.Full (Order.succ nu) g.host ∧
      ∃ (F : Table g.Full) (e : Roster) (W : Name (PosetRO (Pair F e))),
        Calculation L F e W := by
  obtain ⟨g,L,hn,hs,hz,hc,hcc,hu,hi,F,e,hw,he,nt,hp,hchain,hsize,W,ht⟩ :=
    Hosts.Ternary.successive_ternary gch
  exact ⟨rfl,rfl,rfl,isRegular_aleph_one,regular_lam,regular,ground_continuum gch,
    countable_power_of_ch (ground_continuum gch),(locked_hyp gch).power,
    g,L,hn,hs,hz,hc,hcc,hu,F,e,W,on_product gch hc hcc hi hw he nt hp hchain hsize ht⟩
end IU.Model1636.Mixed
