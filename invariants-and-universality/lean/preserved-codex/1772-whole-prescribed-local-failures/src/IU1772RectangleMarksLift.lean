import IU1772RectangleMarksValid
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks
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
variable (se : i ⊆ e) (o : OrdinalSet i)

include se o in
theorem padded_marks (h : Hyp M D L) (idx : Indexed M n) (m : pair r f ∈ C₁)
    (am : a ∈ M) (sa : SmallIn M n a) :
    pair r (f ∪ Extra t i f a) ∈ C₁ ∧ pair (pair r (f ∪ Extra t i f a)) (pair r f) ∈ O₁ := by
  have W := d.space
  obtain ⟨p,u,v,l⟩ := (stage_iff d im se).mp m
  obtain ⟨sub,fm,sf⟩ := short_iff.mp u
  let X := Extra t i f a
  have sm := extra_small W h idx d.reg d.tm im fm am sf sa
  have xm := extra_mem W d.tm im fm am
  have x : f ∪ X ⊆ entries i t :=
    fun _ k => (mem_union.mp k).elim (fun u => v u) (fun u => rel_sub u)
  have inc : f ⊆ f ∪ X := fun _ k => mem_union.mpr (.inl k)
  have y : f ∪ X ∈ Short M n (entries e t) := by
    refine short_iff.mpr ⟨?_,W.union fm xm,small_union W d.nm d.reg fm xm sf sm⟩
    intro z k
    obtain ⟨j,b,w,l,rfl⟩ := mem_prod.mp (x k)
    exact pair_mem_prod.mpr ⟨se b,l⟩
  have ok : pair r (f ∪ X) ∈ C₁ := by
    refine (stage_iff d im se).mpr ⟨p,y,x,?_⟩
    intro j
    induction j using ZFSet.inductionOn with
    | _ j ih =>
      intro ji K jk
      have je := se ji
      have jm := W.down d.em je
      have sj : j ⊆ i := o.1 _ ji
      have oj := o.sub ji
      have q : pair r (trim j t (f ∪ X)) ∈ (Prefix.stage d jm).carrier := by
        obtain ⟨sub,v,w⟩ := short_iff.mp (trim_small W d.nm jm d.tm y)
        refine (stage_iff d jm (d.ord.1 _ je)).mpr ⟨p,short_iff.mpr ⟨?_,v,w⟩,sub,?_⟩
        · exact fun _ k => (short_iff.mp y).1 (mem_inter.mp k).1
        intro k l L a
        unfold Admitted
        rw [trim_twice (t := t) (f := f ∪ X) (show k ⊆ j from oj.1 _ l)]
        exact Legal.cut (ih k l (sj l) L a)
      have b := restrict_stage d se jm oj sj m
      have le := (stage_order d q b).mpr ⟨P.refl ⟨_,p⟩,trim_mono inc⟩
      exact valid W d.tm (Legal.lower (P := Prefix.stage d jm) (p := ⟨_,b⟩) (q := ⟨_,q⟩) le
        (l _ ji K jk))
  exact ⟨ok,(stage_order d ok m).mpr ⟨P.refl ⟨_,p⟩,inc⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
