import IU1772ShadeNext
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
theorem exclude_tag (W : Space M) (ht : t ∈ M)
    (old : Legal C O M U F X t j p f) (low : ∀ x z, pair j (pair x z) ∈ f → z ∈ Z)
    (rig : Rigid t H) (xt : x ∈ t) (yt : y ∈ t) (zt : z ∈ t)
    (u : pair j (image x y) ∈ f ∪ column H Z)
    (v : pair j (outside t z) ∈ f ∪ column H Z) : y ≠ z := by
  rintro rfl
  rcases mem_union.mp u with a|a <;> rcases mem_union.mp v with b|b
  · exact (mixed_iff W ht xt yt yt).1.mp ((old _ (shapes.mpr
      (.inl ⟨_,xt,_,yt,rfl⟩)) a).2 _ (shapes.mpr (.inr ⟨_,yt,rfl⟩)) b) rfl
  · exact mem_irrefl _ ((column_at.mp b).2 ▸ low _ _ a)
  · exact mem_irrefl _ ((column_at.mp a).2 ▸ low _ _ b)
  exact ne_tag xt (rig.1 _ _ _ _ (column_at.mp a).1 (column_at.mp b).1)

theorem merge_legal (W : Space M) (ht : t ∈ M)
    (old : Legal C O M U F X t j p f) (low : ∀ x z, pair j (pair x z) ∈ f → z ∈ Z)
    (rig : Rigid t H)
    (one : ∀ x ∈ t, pair j (image x Z) ∈ H → One M C O U t p (image x Z))
    (self : ∀ x ∈ t, pair j (image x Z) ∈ H →
      Two M C O F X t p (image x Z) (image x Z))
    (both : ∀ x ∈ t, pair j (image x Z) ∈ H → ∀ y ∈ t, ∀ w ∈ t, pair j (image y w) ∈ f →
      Two M C O F X t p (image x Z) (image y w) ∧
      Two M C O F X t p (image y w) (image x Z)) :
    Legal C O M U F X t j p (f ∪ column H Z) := by
  intro a ha ma
  constructor
  · rcases mem_union.mp ma with q|q
    · exact (old a ha q).1
    rcases shapes.mp ha with ⟨x,xt,z,zw,rfl⟩|⟨w,wt,rfl⟩
    · obtain ⟨h,rfl⟩ := column_at.mp q
      exact one x xt h
    exact outside_ok ht (W.down ht wt)
  intro b hb mb
  rcases shapes.mp ha with ⟨x,xt,z,zw,rfl⟩|⟨z,zw,rfl⟩ <;>
    rcases shapes.mp hb with ⟨y,yt,w,wt,rfl⟩|⟨w,wt,rfl⟩
  · rcases mem_union.mp ma with a|a <;> rcases mem_union.mp mb with b|b
    · exact (old _ ha a).2 _ hb b
    · obtain ⟨h,rfl⟩ := column_at.mp b
      exact (both y yt h x xt z zw a).2
    · obtain ⟨h,rfl⟩ := column_at.mp a
      exact (both x xt h y yt w wt b).1
    obtain ⟨u,rfl⟩ := column_at.mp a
    obtain ⟨v,rfl⟩ := column_at.mp b
    obtain rfl := rig.1 _ _ _ _ u v
    exact self x xt u
  · exact (mixed_iff W ht xt zw wt).1.mpr (exclude_tag W ht old low rig xt zw wt ma mb)
  · exact (mixed_iff W ht yt wt zw).2.mpr (exclude_tag W ht old low rig yt wt zw mb ma)
  exact outside_pair ht (W.down ht zw) (W.down ht wt)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
