import IU1772RectangleMarksExtra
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
def Convert (t u v : ZFSet.{u}) := Field v fun w z =>
  Field w fun j _ => u = pair j (outside t z)

theorem convert_mem (W : Space M) (ht : t ∈ M) (xm : X ∈ M) (ym : Y ∈ M) :
    pairSep (Convert t) X Y ∈ M := by
  have tr : Transitive M := fun _ h _ k => W.down h k
  have v := two ht xm
  exact relation W xm ym v _ (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) y z =>
    Field y fun j _ => w.2.1 = pair j (outside t z))
    (fieldTest tr Slot.new.up (fun (w : ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) j _ => w.2.2.2.1 = pair j (outside t w.1))
      (entryShape W Slot.new.up (parameter v 0).up.up.up.up.up.up
        Slot.new.up.up Slot.new.up.up.up.up.up)))

theorem extra_small (W : Space M) (h : Hyp M D L) (idx : Indexed M n) (reg : Regular M n)
    (ht : t ∈ M) (im : I ∈ M) (fm : f ∈ M) (am : a ∈ M)
    (sf : SmallIn M n f) (sa : SmallIn M n a) : SmallIn M n (Extra t I f a) := by
  have m := extra_mem W ht im fm am
  have y := W.union fm am
  have q := W.prod y y
  obtain ⟨i,l,o,s⟩ := small_pairs W h idx reg y (small_union W idx.1 reg fm am sf sa)
  have k := indexed_part W idx reg.1.1 l
  have u := indexed_below W k q s
  refine ⟨i,l,o,compose_injections W m q k.1
    (thin_relation W m u (convert_mem W ht m q) ?_ ?_) s⟩
  · intro x r
    have old := r
    obtain ⟨j,_,b,_,rfl,⟨c,_,v⟩,z,g,rfl,_⟩ := mem_pairSep.mp r
    have n : pair (pair j c) z ∈ prod (f ∪ a) (f ∪ a) :=
      pair_mem_prod.mpr ⟨mem_union.mpr (.inl v),mem_union.mpr (.inr g)⟩
    exact ⟨_,n,rel_pair.mpr ⟨old,n,field_pair.mpr (field_pair.mpr rfl)⟩⟩
  intro x y z r q
  obtain ⟨_,_,a,b,rfl,j,u,rfl,rfl⟩ := rel_pair.mp r
  exact (field_pair.mp (field_pair.mp (rel_pair.mp q).2.2)).symm
end MixedBV.Ground.Relative.Native.Signed.Fusion.RectangleMarks
end
