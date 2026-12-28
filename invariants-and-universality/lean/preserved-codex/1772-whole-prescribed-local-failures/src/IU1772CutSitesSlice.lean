import IU1772CutSitesCover
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
variable (B : GroundZF M)
variable (hn : n ∈ M) (ht : t ∈ M) {Y' : ZFSet.{u}} (hy : Pow M (prod t t) Y')
local notation "Q₀" => firstOrder (Data.space d₀) hn ht hy
local notation "A₀" => together (Data.space d₀) P₀ Q₀

local notation "A₁" => fixed (e := e) d₀ hi hn ht hy ∅
local notation "H₀" => host M t (InternalForcing.carrier A₀)
local notation "Ψ" => Placement.enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
local notation "R₀" => trimTable M (InternalForcing.carrier P₀) n t e
local notation "H₁" => Ample M L (InternalForcing.carrier P₀) (prod e t) (bundle A₁)

variable (om : O ∈ M) (o : Digits O) (am : A ∈ M)
variable (ol : O ⊆ L) (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)
local notation "φ₀" => StationCode.code (Data.space d₀) om o
local notation "Basis" => Anchored (Data.space d₀) φ₀ L (InternalForcing.carrier P₀)
  (InternalForcing.orderCode P₀) (InternalForcing.carrier A₀) O A n t (bundle A₁)
  (InternalForcing.orderCode A₀) H₀ R₀ e B₀ Ω R

include lbl in
theorem at_prefix (h : Hyp M D L) (d : Iteration A₀ n t e R B₀ Ω Γ)
    (je : j ∈ e) (ik : pair j K ∈ B₀)
    {G : Set (P₀).Conditions} (g : Generic P₀ G) :
    let Q := Prefix.stage d (d₀.space.down d.em je)
    let m := graph_mem d₀.space Q.carrier_mem (P₀).carrier_mem
    let S₁ := slice P₀ Q B m g
    Indexed (extension P₀ G) S₁.carrier ∧
    (ChainCondition S₁ t → ∀ x ∈ t, ∀ y ∈ t, ∃ c ∈ t,
      CoversAt Q.carrier Q.orderCode (guest M t Q.carrier K) (filterSet P₀ G) x y c) := by
  intro Q m S₁
  have W := d₀.space
  have U := generic_space B g
  have inc := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
  obtain ⟨c,s,_⟩ := bank_size d₀ hi lbl hn ht hy h
  obtain ⟨dn,_,nt,te⟩ := d₀.true_labels hi lbl
  have re := (ends B c s (site_closed d₀ hi lbl h) (stopped_cc d₀ hi lbl h c) g).2.2.1
  have rt := (thinning d₀ hi lbl g B h).1
  have et := high_index U (inc d.em) re te.1 nt.1
  have it := high_index U (inc ht) rt nt.1 dn
  have jm := W.down d.em je
  have sub : j ⊆ e := d.ord.1 _ je
  have ord := d.ord.sub je
  have sz := (every_stage d₀ hi lbl hn ht hy h d jm sub ord).1
  have ix := indexed_below U et (inc Q.carrier_mem) (lift_injection inc sz.2)
  have ic : Indexed (extension P₀ G) S₁.carrier :=
    Indexed.sub U ix S₁.carrier_mem (fun _ k => ((member P₀ Q B m g).mp k).1)
  have km := (books_iff.mp (pair_mem_prod.mp (d.schedule.1.1 ik)).2).2.1
  refine ⟨ic,?_⟩
  intro cc x k y l
  exact covered W P₀ hn ht hy d jm B g sub ord (guest_mem W ht Q.carrier_mem km)
    (W.down ht k) (W.down ht l) c.upper.idx c.lower.rt nt.1 ic it rt
    (true_next B g nt rt.1) cc
end MixedBV.Ground.Relative.Native.Signed.Fusion.CutSites
end
