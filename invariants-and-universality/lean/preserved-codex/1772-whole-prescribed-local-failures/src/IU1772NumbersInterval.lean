import IU1772NumbersLower
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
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
local notation "Ψ" => enlarged M t (InternalForcing.orderCode A₀) H₀
local notation "D₁" => raw M (InternalForcing.carrier A₀) n t e
include lbl B in
theorem interval (h : Hyp M D L) (c : Capacity M n t e)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    {P : InternalForcing M} {H : Set P.Conditions} (gen : Generic P H)
    (gs : filterSet P₀ G ∈ extension P H)
    (f : Fits M e P.carrier) (cl : ClosedAt P n) (cc : ChainCondition P e) :
    let N := extension P H
    ∀ r ∈ N, Below N n r → Below N r t → PowerSize N r e := by
  have W := generic_space B gen
  have V₀ := d₀.space
  have sub := ground_subset_extension P (B.basic.checkFragment P) gen
  have em := sub c.upper.tm
  have tm := c.lower.tm
  have nm := c.lower.idx.1
  obtain ⟨dn,_,nt,te⟩ := d₀.true_labels hi lbl
  obtain ⟨_,rn,re,_⟩ := ends B c f cl cc gen
  have ie := high_index W em re te.1 nt.1
  obtain ⟨Z,pc⟩ := W.power (W.prod (sub nm) (sub nm))
  have nn := V₀.prod nm nm
  have ot := nt.2.1.1
  have bnt := identity_below V₀ nm (b := t) (fun _ k => ot.1 _ nt.1 _ k)
  have sz := upper B h dn hi c te f cl cc gen
    ⟨nn,compose_injections V₀ nn nm tm c.lower.sq bnt⟩ pc
  have lo := lower d₀ hi lbl B h c g W sub gs rn.1 pc (indexed_below W ie pc.1 sz)
  obtain ⟨A,pa⟩ := W.power (sub tm)
  have hi₁ := upper B h dn hi c te f cl cc gen
    ⟨tm,identity_below V₀ tm (fun _ k => k)⟩ pa
  intro N r rm nr rt
  obtain ⟨R,pr⟩ := W.power rm
  have xy := compose_injections W (W.prod (sub nm) (sub nm)) (sub nm) rm
    (lift_injection sub c.lower.sq) nr
  have b := power_inj W (W.prod (sub nm) (sub nm)) rm pc pr xy
  have a := power_inj W rm (sub tm) pr pa rt
  refine ⟨R,pr.1,?_,bernstein W pr.1 em (compose_injections W pr.1 pa.1 em a hi₁)
    (compose_injections W em pc.1 pr.1 lo b)⟩
  intro z m
  exact ⟨fun k _ l => ((pr.2 z).mp k).2 l,fun k => (pr.2 z).mpr ⟨m,fun _ l => k _ l⟩⟩

def Spectrum (N n t e : ZFSet.{u}) :=
  PowerSize N n e ∧ PowerSize N t e ∧
    ∀ r ∈ N, Below N n r → Below N r t → PowerSize N r e

theorem spectrum (W : Space N) (nm : n ∈ N) (tm : t ∈ N) (s : n ⊆ t)
    (p : ∀ r ∈ N, Below N n r → Below N r t → PowerSize N r e) : Spectrum N n t e :=
  ⟨p n nm (identity_below W nm (fun _ k => k)) (identity_below W nm s),
    p t tm (identity_below W nm s) (identity_below W tm (fun _ k => k)),p⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end
