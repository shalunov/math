import IU1772WalkMarksMerge
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade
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
include lbl am ol lang in
theorem original_cc (h : Hyp M D L) (z : CollectionZF M)
    (d : Iteration A₀ n t e R B₀ Ω Γ) (b : Basis)
    {G : Set (P₀).Conditions} (g : Generic P₀ G)
    (im : I ∈ M) (s : I ⊆ e) (oi : OrdinalSet I) :
    let Q := Prefix.stage d im
    let m := graph_mem d₀.space Q.carrier_mem (P₀).carrier_mem
    let S₁ := slice P₀ Q B m g
    ChainCondition S₁ t := by
  induction I using ZFSet.inductionOn with
  | _ I step =>
    intro Q m S₁
    have ih (j) (ji : j ∈ I) :
        let R' := Prefix.stage d (d₀.space.down d.em (s ji))
        let m' := graph_mem d₀.space R'.carrier_mem (P₀).carrier_mem
        ChainCondition (slice P₀ R' B m' g) t :=
      step j ji (d₀.space.down d.em (s ji)) (d.ord.1 _ (s ji)) (oi.sub ji)
    have W := d₀.space
    have V' := generic_space B g
    have inc := ground_subset_extension P₀ (B.basic.checkFragment P₀) g
    obtain ⟨c,p,_⟩ := bank_size d₀ hi lbl hn ht hy h
    obtain ⟨dn,_,nt,te⟩ := d₀.true_labels hi lbl
    have re := (ends B c p (site_closed d₀ hi lbl h) (stopped_cc d₀ hi lbl h c) g).2.2.1
    have et := high_index V' (inc d.em) re te.1 nt.1
    have sz := (every_stage d₀ hi lbl hn ht hy h d im s oi).1
    have ix := indexed_below V' et (inc Q.carrier_mem) (lift_injection inc sz.2)
    have ic : Indexed (extension P₀ G) S₁.carrier :=
      Indexed.sub V' ix S₁.carrier_mem (fun _ k => ((member P₀ Q B m g).mp k).1)
    obtain ⟨sh,cl⟩ := original_closure d₀ hi lbl B hn ht hy h d g im s oi
  
    obtain ⟨_,_,_,_,_,_,v⟩ := original_capture d₀ hi lbl B hn ht hy om o am ol lang h z d b
    refine amalgamation_cc W P₀ hn ht hy d im B g s oi (W.down hn dn) dn hi (d₀.ordinal.sub lbl.2.1)
      ?_ (original_prepares d₀ hi lbl B hn ht hy om o am ol lang h z d b g im s oi ih)
      ic sh cl (original_layout d₀ hi lbl B hn ht hy om o am ol lang h z d b g im s oi ih)
    intro j ji K jk Q'
    obtain ⟨N,eq,_⟩ := v j (s ji) K jk
    exact ⟨N,eq⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.WalkMarks
end
