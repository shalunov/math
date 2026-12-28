import IU1772MixedBankProjection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Greatest (P : InternalForcing M) (x : ZFSet.{u}) :=
  x ∈ P.carrier ∧ ∀ y ∈ P.carrier, pair y x ∈ P.orderCode

def basePoint := pair vacant (pair (∅ : ZFSet.{u}) ∅)
def extendedPoint := pair (basePoint.{u}) ∅

theorem first_top (W : Space M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y) (dn : D ∈ n) (o : OrdinalSet D) :
    Greatest (firstOrder W hn ht hy) (pair ∅ ∅) := by
  have m := empty_mem W hn
  have b := first_empty hy m o dn
  refine ⟨b,?_⟩
  intro y k
  obtain ⟨a,sa,f,sf,rfl,g⟩ := mem_pairSep.mp k
  have u := (short_iff.mp sa).2.1
  have l := ((hy.2 _).mp sf).1
  exact rel_pair.mpr ⟨k,b,(cmp_iff u l m m).mpr
    ⟨fun _ q => (notMem_empty _ q).elim,fun _ q => (notMem_empty _ q).elim⟩⟩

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

include lbl in
theorem prep_top : Greatest P₀ vacant := by
  have m := (d₀.vacancies hi lbl).1
  refine ⟨(d₀.site_iff hi lbl).mpr m,?_⟩
  intro y h
  have p := (d₀.site_iff hi lbl).mp h
  exact (d₀.order_iff hi lbl).mpr ⟨p,m,vacant_top p (empty_mem d₀.space d₀.dom)⟩

include lbl in
theorem iteration_top (d : Iteration A₀ n t e R B₀ Ω Γ) :
    Greatest (Prefix.stage d d.em) extendedPoint := by
  have W := d₀.space
  obtain ⟨dn,rn,_⟩ := d₀.true_labels hi lbl
  have od := rn.1.1.sub dn
  have a := prep_top d₀ hi lbl
  have b := first_top W hn ht hy dn od
  have h : basePoint ∈ (A₀).carrier := pair_mem_prod.mpr ⟨a.1,b.1⟩
  have k := stage_zero d dn od d.em (fun _ l => l) h
  refine ⟨k,?_⟩
  intro y z
  obtain ⟨c,cm,f,_,rfl⟩ := mem_prod.mp (bounded d (im := d.em) z)
  refine (stage_order d z k).mpr ⟨?_,fun _ t => (notMem_empty _ t).elim⟩
  obtain ⟨p,u,q,v,rfl⟩ := mem_prod.mp cm
  exact (together_le W P₀ Q₀ u v a.1 b.1).mpr ⟨a.2 _ u,b.2 _ v⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.MixedBank
end
