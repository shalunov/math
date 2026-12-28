import IU1772JumpsInterval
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
theorem prior_same (a₁ : Initial M a) (b₁ : Initial M b) (u : Next M a t) (v : Next M b t) :
    a = b := by
  rcases u.2.1.1.2.2 _ u.1 _ v.1 with m|m|m
  · exact (u.2.2 _ v.1 ⟨m,b₁⟩).elim
  · exact m
  exact (v.2.2 _ u.1 ⟨m,a₁⟩).elim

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
theorem ordinary_next (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G)
    (ir : Infinite M r) (k : ¬ RangeAt D V r) (sm : s ∈ M) (rs : Next M r s) :
    let N := extension b₀.forcing G
    Regular N s ∧ Infinite N s ∧ Next N r s := by
  intro N
  have W := generic_space B g
  have sub := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  have q := ground_successor d₀.space h om o sm ir rs
  rcases reg_or_drop W (sub sm) q.1.1 with re|⟨I,v⟩
  · exact ⟨re,⟨re.1,(next_inf ir rs).2⟩,true_next B g rs re.1⟩
  obtain ⟨i,hi,n,t,e,l,_,rfl,_⟩ := drop_exact d₀ om o B h b₀ sr f g sm q v
  obtain ⟨_,rn,nt,_⟩ := d₀.true_labels hi l
  exact (k ⟨i,hi,prior_same rn.1 ir.1 nt rs ▸ l.2.2.2.1⟩).elim

theorem sized (W : Space M) (h : Hyp M D L)
    (U : Space N) (sub : M ⊆ N) (rm : r ∈ M) (ir : Infinite M r)
    (sm : s ∈ M) (rs : Next M r s) (pc : Pow N r Y) (sz : Below N Y s) :
    PowerSize N r s := by
  obtain ⟨t,_,rt,_,A,pa,_,b⟩ := step_power W h rm ir
  have k := next_unique rt rs
  subst t
  have ay : A ⊆ Y := fun z l => (pc.2 z).mpr ⟨sub (W.down pa.1 l),((pa.2 z).mp l).2⟩
  refine ⟨Y,pc.1,?_,bernstein U pc.1 (sub sm) sz
    (compose_injections U (sub sm) (sub pa.1) pc.1 (lift_injection sub b)
      (identity_below U (sub pa.1) ay))⟩
  intro z zm
  exact ⟨fun k _ l => ((pc.2 z).mp k).2 l,fun k => (pc.2 z).mpr ⟨zm,fun _ l => k _ l⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
