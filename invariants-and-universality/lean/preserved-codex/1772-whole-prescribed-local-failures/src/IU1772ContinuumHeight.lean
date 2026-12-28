import IU1772ContinuumRank
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (P : InternalForcing M) (B : GroundZF M) (col : CollectionZF M)
include P B col in
theorem ranked_exists (xm : x ∈ M) : ∃ F ∈ M, Certifies M x F := by
  have W := ground_space P B
  have b := B.basic.checkFragment P
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    obtain ⟨A,am,l⟩ := collect_partial W col (r := Certifies M) (two xm xm)
      (certTest W input.up Slot.new) xm
    obtain ⟨C,cm,k⟩ := select W am (two xm xm) (rankTest W input)
    let U := sUnion C
    have um : U ∈ M := b.sUnion cm
    have ru : Ranked M U := by
      intro p m
      obtain ⟨f,fc,pf⟩ := mem_sUnion.mp m
      obtain ⟨y,ym,r,rm,e,o,j⟩ := ((k f).mp fc).2 p pf
      refine ⟨y,ym,r,rm,e,o,?_⟩
      intro t h
      obtain ⟨a,ar,w⟩ := j t h
      exact ⟨a,ar,mem_sUnion.mpr ⟨f,fc,w⟩⟩
    obtain ⟨T,tm,u,tr⟩ := transitiveCover P b um
    obtain ⟨r,rm,o,s⟩ := ord_cover W tm (fun _ m _ a => tr _ m _ a)
    let F := insert (pair x r) U
    have fm : F ∈ M := insert_mem W (W.pairing xm rm) um
    have old {p} (p₀ : p ∈ U) : p ∈ F := mem_insert_iff.mpr (.inr p₀)
    refine ⟨F,fm,?_,r,rm,mem_insert _ _⟩
    intro p m
    rcases mem_insert_iff.mp m with eq|w
    · refine ⟨x,xm,r,rm,eq,o,?_⟩
      intro y h
      obtain ⟨g,ga,q,a,_,d⟩ := l y h (ih y h (W.down xm h))
      have p₁ : pair y a ∈ U := mem_sUnion.mpr ⟨g,(k g).mpr ⟨ga,q⟩,d⟩
      have oa := (split_iff.mp (ru _ p₁)).2.2.1
      have t₁ : ({y,a} : ZFSet.{u}) ∈ pair y a :=
        mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))
      have a₁ : a ∈ ({y,a} : ZFSet.{u}) := mem_insert_iff.mpr (.inr (mem_singleton.mpr rfl))
      exact ⟨a,s _ (tr _ (tr _ (tr _ u _ p₁) _ t₁) _ a₁) oa,old p₁⟩
    obtain ⟨y,ym,a,v,j,oa,p₁⟩ := ru p w
    refine ⟨y,ym,a,v,j,oa,?_⟩
    intro i h
    obtain ⟨t,k',m'⟩ := p₁ i h
    exact ⟨_,k',old m'⟩

include P B col in
theorem height : Height M := by
  intro x xm
  obtain ⟨F,_,q,a,am,p⟩ := ranked_exists P B col xm
  obtain ⟨T,tm,at',tr⟩ := transitiveCover P (B.basic.checkFragment P) am
  obtain ⟨r,rm,o,w⟩ := ord_cover (ground_space P B) tm (fun _ s _ l => tr _ s _ l)
  have h := w _ at' (split_iff.mp (q _ p)).2.2.1
  exact ⟨r,rm,o,(rank_bound q p).trans_lt (rank_lt_of_mem h)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Continuum
end
