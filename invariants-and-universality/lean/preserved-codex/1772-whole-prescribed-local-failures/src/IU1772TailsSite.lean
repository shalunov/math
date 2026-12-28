import IU1772TailsClosed
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D)
theorem tag_size (P : InternalForcing M) (jm : j ∈ M) (l : Link U A R i j P) :
    Below M (b₀.site hi).carrier P.carrier := by
  have W := b₀.space
  let Z := pairSep (fun x y => x = pair j y) (b₀.site hi).carrier P.carrier
  have a := two jm jm
  have m : Z ∈ M := relation W (b₀.site hi).carrier_mem P.carrier_mem a _
    (Test.pairIs W (parameter a 0).up.up Slot.new Slot.new.up)
  refine ⟨Z,m,⟨rel_sub,?_⟩,?_⟩
  · intro x u
    obtain ⟨y,k,r⟩ := (l.1 _).mp u
    exact ⟨y,rel_pair.mpr ⟨u,k,r⟩,fun _ s => (pair_inj.mp ((rel_pair.mp s).2.2.symm.trans r)).2⟩
  intro x y z p q
  exact (rel_pair.mp p).2.2.trans (rel_pair.mp q).2.2.symm

variable (d₀ : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
variable (lbl : Labels L V T E i n t e)
include lbl in
theorem mixed_site (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F) :
    ClosedAt (b₀.site hi) n ∧ Fits M e (b₀.site hi).carrier := by
  have W := d₀.space
  have hn := W.down d₀.bound lbl.1
  have ht := W.down d₀.bound lbl.2.1
  have he := W.down d₀.bound lbl.2.2.1
  obtain ⟨Y',hy⟩ := W.power (W.prod ht ht)
  have tr {j} (P : InternalForcing M) (jm : j ∈ M) (l : Link V₁ Y₁ Z₁ i j P)
      (c : ClosedAt P n) (s : Fits M e P.carrier) :
      ClosedAt (b₀.site hi) n ∧ Fits M e (b₀.site hi).carrier :=
    ⟨tag_closed b₀ hi P jm l hn c,(b₀.site hi).carrier_mem,compose_injections W
      (b₀.site hi).carrier_mem P.carrier_mem he (tag_size b₀ hi P jm l) s.2⟩
  by_cases si : i ∈ S
  · have p := (to_stop d₀ hi b₀ (pool_index W h d₀.supports d₀.incidences sr).1 si).1
    exact tr _ d₀.dom p (site_closed d₀ hi lbl h) (bank_size d₀ hi lbl hn ht hy h).2.1
  obtain ⟨_,_,_,_,d,_,p⟩ := to_signed d₀ om o hi lbl hn ht hy b₀ sr si f
  obtain ⟨s,c,_⟩ := every_stage d₀ hi lbl hn ht hy h d d.em (fun _ a => a) d.ord
  exact tr _ (W.down d₀.dom hi) p.1 c s
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end
