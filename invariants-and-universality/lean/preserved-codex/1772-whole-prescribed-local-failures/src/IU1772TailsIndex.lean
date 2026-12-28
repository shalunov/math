import IU1772RealizationProduct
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
theorem room_index (W : Space M) (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (hi : i ∈ D) (dl : D ∈ L) (ix : Indexed M X) (iy : Indexed M Y) : Indexed M (X ∪ Y) := by
  obtain ⟨χ,m,l,j,r,a,b⟩ := high_bound W h om o (digits_sub o h.singular.1) ix iy
  have c := self_index W m j
  have d := j.1.1.1 _ l _ dl
  have e := j.1.1.1 _ d _ hi
  have sm {x} (xm : x ∈ M) (s : SmallIn M χ x) : Below M x χ := by
    obtain ⟨z,u,_,k⟩ := s
    exact compose_injections W xm (W.down m u) m k (identity_below W (W.down m u)
      (fun _ v => j.1.1.1 _ u _ v))
  exact ⟨W.union ix.1 iy.1,χ,m,j,sum_below W c (square W h c r d hi) d e
    (fun q => mem_irrefl _ (q ▸ hi)) ix.1 iy.1 (sm ix.1 a) (sm iy.1 b)⟩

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
include d₀ om o in
theorem range_index (h : Hyp M D L)
    (sr : Pow M (prod L (prod L L)) Ξ) : Indexed M V₁ := by
  have W := d₀.space
  obtain ⟨r,rl,_⟩ := h.singular.2
  obtain ⟨i,hi,_,_,_,_⟩ := d₀.scale.1.2.2 _ rl
  obtain ⟨n,_,_,l⟩ := d₀.labels hi
  obtain ⟨dn,_,_⟩ := d₀.true_labels hi l
  have dl := d₀.ordinal.1 _ l.1 _ dn
  have b := base_index W h
  have s := Indexed.sub W b (singleton_mem W d₀.dom) (fun _ m => (mem_singleton.mp m).symm ▸ dl)
  have d := indexed_part W b d₀.ordinal dl
  have p := Indexed.product W h (Indexed.power W h b d₀.supports)
    (Indexed.power W h (Indexed.product W h b b) d₀.incidences)
  exact room_index W h om o hi dl (Indexed.product W h s (Indexed.product W h p p))
    (Indexed.product W h d (pool_index W h d₀.supports d₀.incidences sr))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end
