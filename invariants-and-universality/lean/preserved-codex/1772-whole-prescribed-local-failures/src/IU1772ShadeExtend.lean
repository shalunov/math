import IU1772ShadeMerge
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
variable {P : InternalForcing M} (d : Iteration P n t e R B₀ V Γ)
    (im : i ∈ M) (se : i ⊆ e) (oi : OrdinalSet i)
local notation "C₁" => InternalForcing.carrier (Prefix.stage d im)
local notation "O₁" => InternalForcing.orderCode (Prefix.stage d im)

include oi in
theorem extend_marks (m : pair p f ∈ C₁) (k : q ∈ P.carrier) (le : pair q p ∈ P.orderCode)
    (g' : g ∈ Short M n (entries i t))
    (ok : ∀ j (ji : j ∈ i), ∀ K, pair j K ∈ B₀ →
      let Q := Prefix.stage d (d.space.down d.em (se ji))
      pair q (trim j t (f ∪ g)) ∈ Q.carrier →
        pair (pair q (trim j t (f ∪ g))) (pair p (trim j t f)) ∈ Q.orderCode →
          Admitted d (se ji) K q (f ∪ g)) :
    pair q (f ∪ g) ∈ C₁ ∧ pair (pair q (f ∪ g)) (pair p f) ∈ O₁ := by
  have W := d.space
  obtain ⟨_,u,v,_⟩ := (stage_iff d im se).mp m
  obtain ⟨_,fm,sf⟩ := short_iff.mp u
  obtain ⟨sg,gm,gs⟩ := short_iff.mp g'
  have x : f ∪ g ⊆ entries i t :=
    fun _ k => (mem_union.mp k).elim (fun u => v u) (fun u => sg u)
  have inc : f ⊆ f ∪ g := fun _ k => mem_union.mpr (.inl k)
  have y : f ∪ g ∈ Short M n (entries e t) := by
    refine short_iff.mpr ⟨?_,W.union fm gm,small_union W d.nm d.reg fm gm sf gs⟩
    intro z l
    obtain ⟨j,b,w,l',rfl⟩ := mem_prod.mp (x l)
    exact pair_mem_prod.mpr ⟨se b,l'⟩
  have next : pair q (f ∪ g) ∈ C₁ := by
    refine (stage_iff d im se).mpr ⟨k,y,x,?_⟩
    intro j
    induction j using ZFSet.inductionOn with
    | _ j ih =>
      intro ji K jk
      have je := se ji
      have jm := W.down d.em je
      have sj : j ⊆ i := oi.1 _ ji
      have oj := oi.sub ji
      have l : pair q (trim j t (f ∪ g)) ∈ (Prefix.stage d jm).carrier := by
        obtain ⟨sub,v,w⟩ := short_iff.mp (trim_small W d.nm jm d.tm y)
        refine (stage_iff d jm (d.ord.1 _ je)).mpr ⟨k,short_iff.mpr ⟨?_,v,w⟩,sub,?_⟩
        · exact fun _ a => (short_iff.mp y).1 (mem_inter.mp a).1
        intro k h L a
        unfold Admitted
        rw [trim_twice (t := t) (f := f ∪ g) (show k ⊆ j from oj.1 _ h)]
        exact Legal.cut (ih k h (sj h) L a)
      have b := restrict_stage d se jm oj sj m
      exact ok _ ji _ jk l ((stage_order d l b).mpr ⟨le,trim_mono inc⟩)
  exact ⟨next,(stage_order d next m).mpr ⟨le,inc⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Shade
end
