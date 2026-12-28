import IU1772BoardsRigid
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {a₁ a₂ b₁ b₂ : ZFSet.{u}}
theorem target (p : Panel M C n t I a b f) (k : pair j (pair x z) ∈ f) : z ∈ a :=
  p.2.2.2.2.2.2.1 (touches k (pair_mem_prod.mp
    (pair_mem_prod.mp ((short_iff.mp p.2.2.2.1).1 k)).2).2)

theorem reverse (m : Mutual a b f v c g) : Mutual v c g a b f :=
  ⟨fun _ h r _ u k => (m.1 _ r h _ k u).symm,fun _ h r _ u k _ => (m.2 _ r h _ k u _).symm⟩

theorem no_earlier (p : Panel M C n t I a b f) (q : Panel M C n t I v c g)
    (m : Mutual a b f v c g) (xt : x ∈ t)
    (k : pair j (image x z) ∈ f) (l : pair j (image x w) ∈ g) (zw : z ∈ w) : False := by
  have z' := q.2.2.2.2.2.2.2.2.1 _ _ _ l xt _ zw (p.2.2.2.2.1 _ k)
  have v' := (m.2 _ ⟨_,k⟩ ⟨_,l⟩ _ (target p k) z' x).mp k
  exact mem_irrefl _ ((q.2.2.2.2.2.1.2 _ _ _ _ xt v' l) ▸ zw)

theorem union_rigid (o : OrdinalSet t) (p : Panel M C n t I a b f)
    (q : Panel M C n t I v c g) (m : Mutual a b f v c g) : Rigid t (f ∪ g) := by
  have f₀ := p.2.2.2.2.2.1
  have g₀ := q.2.2.2.2.2.1
  have cross {j x z y} (k : pair j (pair x z) ∈ f) (l : pair j (pair y z) ∈ g) : x = y :=
    f₀.1 _ _ _ _ k ((m.2 _ ⟨_,k⟩ ⟨_,l⟩ _ (target p k) (target q l) _).mpr l)
  have distinct {j x z w} (xt : x ∈ t) (k : pair j (image x z) ∈ f)
      (l : pair j (image x w) ∈ g) : z = w := by
    have zt := (short_iff.mp p.1).1 (target p k)
    have wt := (short_iff.mp q.1).1 (target q l)
    rcases o.2.2 _ zt _ wt with h|h|h
    · exact (no_earlier p q m xt k l h).elim
    · exact h
    exact (no_earlier q p (reverse m) xt l k h).elim
  constructor
  · intro j x y z k l
    rcases mem_union.mp k with r|r <;> rcases mem_union.mp l with s|s
    · exact f₀.1 _ _ _ _ r s
    · exact cross r s
    · exact (cross s r).symm
    exact g₀.1 _ _ _ _ r s
  intro j x z w xt k l
  rcases mem_union.mp k with r|r <;> rcases mem_union.mp l with s|s
  · exact f₀.2 _ _ _ _ xt r s
  · exact distinct xt r s
  · exact (distinct xt s r).symm
  exact g₀.2 _ _ _ _ xt r s
end MixedBV.Ground.Relative.Native.Signed.Fusion.Boards
end
