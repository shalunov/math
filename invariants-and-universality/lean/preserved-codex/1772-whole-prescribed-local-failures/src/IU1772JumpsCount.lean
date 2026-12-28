import IU1772JumpsOrdinary
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem count_power (W : Space M) (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (rm : r ∈ M) (ir : Infinite M r) (rs : Next M r s)
    (b : Fits M r X) (c : Fits M r Y) (p : Pow M (prod X Y) Z) : Fits M s Z := by
  have k := b.prod W rm (infinite_square W h om o rm ir) c
  obtain ⟨t,tm,v,_,A,q,u,_⟩ := step_power W h rm ir
  have e := next_unique v rs
  subst t
  exact ⟨p.1,compose_injections W p.1 q.1 tm (power_inj W k.1 rm p q k.2) u⟩

theorem small_order {P : InternalForcing M} {G : Set P.Conditions}
    (B : GroundZF M) (g : Generic P G) (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (U : Space N) (sub : M ⊆ N) (fil : filterSet P G ∈ N)
    (rm : r ∈ M) (ir : Infinite M r) (sm : s ∈ M) (rs : Next M r s) (si : Infinite N s)
    (b : Below M P.carrier r) (all : ∀ y ∈ N, y ⊆ r → y ∈ extension P G) :
    PowerSize N r s := by
  have W := ground_space P B
  obtain ⟨Y,pc⟩ := U.power (sub rm)
  obtain ⟨Z,pz⟩ := W.power (W.prod rm P.carrier_mem)
  have k := count_power W h om o rm ir rs ⟨rm,identity_below W rm (fun _ x => x)⟩
    ⟨P.carrier_mem,b⟩ pz
  apply sized W h U sub rm ir sm rs pc
  apply count_roster U sub fil rm k (self_index U (sub sm) si) pc
  intro y m
  obtain ⟨u,l⟩ := (pc.2 y).mp m
  obtain ⟨F,fm,t,v⟩ := reading P B g rm (all y u l)
  exact ⟨F,(pz.2 F).mpr ⟨fm,t⟩,read_filter F t v⟩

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
variable (B : GroundZF M)
include B in
theorem high (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (rm : r ∈ M) (ir : Infinite M r) (k : L ∈ r) (sm : s ∈ M) (rs : Next M r s) :
    let N := extension b₀.forcing G
    Regular N s ∧ Next N r s ∧ PowerSize N r s := by
  intro N
  have nr : ¬ RangeAt D V r := by
    rintro ⟨i,hi,v⟩
    have a := (pair_mem_prod.mp (d₀.scale.1.1.1 v)).2
    exact mem_irrefl _ (d₀.ordinal.1 _ a _ k)
  obtain ⟨re,inf,nx⟩ := ordinary_next d₀ om o B h b₀ sr f g ir nr sm rs
  obtain ⟨a,am,la,_⟩ := h.gch L h.bound h.singular.1
  have sz := total_size d₀ om o h b₀ sr f la
  have W := d₀.space
  have u := compose_injections W b₀.forcing.carrier_mem am rm sz
    (identity_below W am (next_below ir.1 la k))
  exact ⟨re,nx,small_order B g h om o (generic_space B g)
    (ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g)
    (filterSet_mem_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g)
    rm ir sm rs inf u (fun _ m _ => m)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
