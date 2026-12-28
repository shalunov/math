import IU1772WiresSaturate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "C₁" => InternalForcing.carrier Q₁
local notation "O₁" => InternalForcing.orderCode Q₁
local notation "E₁" => entries e t
local notation "D₁" => raw M (InternalForcing.carrier P) n t e
local notation "T₁" => tickets M D₁ V t (InternalForcing.orderCode P) B₀ Γ O₁ E₁ C₁
variable (je : j ∈ e) (jk : pair j K ∈ B₀)
local notation "Qⱼ" => Prefix.stage d (Space.down (Iteration.space d) (Iteration.em d) je)
local notation "Cⱼ" => InternalForcing.carrier Qⱼ
local notation "Oⱼ" => InternalForcing.orderCode Qⱼ
local notation "Gⱼ" => guest M t Cⱼ K
local notation "task" => pair (pair j (image x z)) (pair j (image y w))
include jk in
theorem ticket_read (hx : x ∈ t) (hz : z ∈ t) (hy : y ∈ t) (hw : w ∈ t) (hp : p ∈ C₁) :
    pair task p ∈ T₁ ↔ ∃ b ∈ Cⱼ, Under b z ∧ Verdict Cⱼ Oⱼ Gⱼ x y b ∧ pair p b ∈ O₁ := by
  have W := d.space
  have jm := W.down d.em je
  have xm := W.down d.tm hx
  have zm := W.down d.tm hz
  have ym := W.down d.tm hy
  have wm := W.down d.tm hw
  constructor
  · intro u
    obtain ⟨_,_,l,_,r,_,s,_,q,_,e₁,e₂,_,_,rfl,_,_,rfl,A,_,jA,_,_,rfl,v⟩ :=
      (split_iff.mp (rel_pair.mp u).2.2).2.2
    obtain ⟨rfl,eq⟩ := pair_inj.mp e₁
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (pair_inj.mp e₂).2
    rw [(d.schedule.1.2 _ je).unique jA jk] at v
    exact v
  intro h
  have cm := (Qⱼ).carrier_mem
  refine rel_pair.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr
    ⟨je,shapes.mpr (.inl ⟨_,hx,_,hz,rfl⟩)⟩,pair_mem_prod.mpr
    ⟨je,shapes.mpr (.inl ⟨_,hy,_,hw,rfl⟩)⟩⟩,hp,split_iff.mpr
    ⟨W.pairing jm (W.pairing xm zm),W.pairing jm (W.pairing ym wm),
      _,jm,_,xm,_,zm,_,ym,_,wm,rfl,rfl,_,cm,rfl,_,(Qⱼ).order_mem,rfl,_,?_,jk,
      _,guest_mem W d.tm cm ?_,rfl,h⟩⟩
  · exact (books_iff.mp (pair_mem_prod.mp (d.schedule.1.1 jk)).2).2.1
  exact (books_iff.mp (pair_mem_prod.mp (d.schedule.1.1 jk)).2).2.1
end MixedBV.Ground.Relative.Native.Signed.Fusion.Wires
end
