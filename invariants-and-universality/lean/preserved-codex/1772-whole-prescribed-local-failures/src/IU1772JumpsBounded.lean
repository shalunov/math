import IU1772JumpsCount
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
def Accum (L V T E H r : ZFSet.{u}) :=
  ∀ x ∈ r, ∃ i ∈ H, ∃ n t e, Labels L V T E i n t e ∧ x ∈ n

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
include d₀ in
theorem bounded_card (hm : H ⊆ D) (lim : Limit H)
    (rm : r ∈ M) (ir : Infinite M r) (bad : ¬ Accum L V T E H r) :
    ∃ a ∈ r, Infinite M a ∧ D ∈ a ∧ ∀ i ∈ H, ∀ n t e, Labels L V T E i n t e → e ⊆ a := by
  have W := d₀.space
  unfold Accum at bad
  push Not at bad
  obtain ⟨x,xr,l⟩ := bad
  have xm := W.down rm xr
  obtain ⟨a,⟨ar,b,k⟩,_⟩ := ir.1.1.least (d := fun a => Below M x a)
    ⟨x,xr,identity_below W xm (fun _ u => u)⟩
  have am := W.down rm ar
  have ia : Initial M a :=
    ⟨ir.1.1.sub ar,fun i im c => k _ im (compose_injections W xm am (W.down am im) b c)⟩
  have bound {i n t e} (u : i ∈ H) (v : Labels L V T E i n t e) : n ⊆ a := by
    obtain ⟨_,rn,_⟩ := d₀.true_labels (hm u) v
    have p : n ⊆ x := by
      rcases comparable rn.1.1 (ir.1.1.sub xr) with s|s
      · exact s
      by_cases z : x = n
      · exact fun _ j => z.symm ▸ j
      exact (l i u n t e v (ord_cut (ir.1.1.sub xr) rn.1.1 s z)).elim
    rcases comparable rn.1.1 ia.1 with s|s
    · exact s
    by_cases z : a = n
    · exact fun _ j => z.symm ▸ j
    exact (rn.1.2 _ (ord_cut ia.1 rn.1.1 s z)
      (restrict_below W (W.down d₀.bound v.1) xm am p b)).elim
  obtain ⟨i,u,_⟩ := lim.1
  obtain ⟨n,t,e,v⟩ := d₀.labels (hm u)
  have inf := (site_infinite d₀ (hm u) v).1
  have ia' : Infinite M a := by
    refine ⟨ia,?_⟩
    intro m
    by_cases z : n = a
    · exact inf.2 (z.symm ▸ m)
    exact inf.2 ⟨inf.1.1,m.2.2 _ (ord_cut inf.1.1 ia.1 (bound u v) z),
      fun _ j => m.2.2 _ (bound u v j)⟩
  refine ⟨a,ar,ia',bound u v (d₀.true_labels (hm u) v).1,?_⟩
  intro j m x y z p
  obtain ⟨q,mq,kq⟩ := lim.2 _ m
  obtain ⟨_,_,_,w⟩ := d₀.labels (hm mq)
  exact ia.1.1 _ (bound mq w (spaced d₀ (hm mq) w (hm m) p kq).2.2)

theorem bounded_size (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    (hm : H ∈ M) (sub : H ⊆ D) (lim : Limit H)
    (rm : r ∈ M) (ir : Infinite M r) (bad : ¬ Accum L V T E H r) :
    Below M (b₀.left hm sub).carrier r := by
  have W := d₀.space
  obtain ⟨a,ar,ia,da,q⟩ := bounded_card d₀ sub lim rm ir bad
  have am := W.down rm ar
  obtain ⟨t,tm,nx,_⟩ := h.gch a am ia
  refine compose_injections W (b₀.left hm sub).carrier_mem tm rm
    (Heads.power_count (b₀.narrow hm sub) h om o (range_index d₀ om o h sr) am ia nx
      (fun _ l => ia.1.1.1 _ da _ (sub l)) ?_) (identity_below W tm (next_below ir.1 nx ar))
  intro j u
  obtain ⟨_,_,_,p⟩ := d₀.labels (sub u)
  exact fiber_fits d₀ om o (sub u) p h b₀ sr f am (q _ u _ _ _ p)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Jumps
end
