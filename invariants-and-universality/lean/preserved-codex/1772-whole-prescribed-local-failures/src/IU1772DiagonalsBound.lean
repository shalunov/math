import IU1772DiagonalsSeen
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem fibre (d : LimitBase N r O) (hm : H ∈ N) (cr : C ∈ r)
    (ar : a ∈ r) (tr : t ∈ r) (xt : x ∈ insert a a) (am : a ⊆ t) (ct : C ⊆ t) :
    Below N (payload r (bank N r H C a) x) t := by
  have W := d.space
  have ma := W.down d.rm ar
  have mc := W.down d.rm cr
  have xm := W.down (insert_mem W ma ma) xt
  have pm := payload_mem' W d.rm (bank_mem W d.rm hm mc ma) xm
  by_cases xb : x = a
  · subst x
    refine identity_below W pm ?_
    intro b h
    rcases (rel_pair.mp (payload_iff.mp h).2).2.2 with l|l
    · exact am l.2
    exact (mem_asymm l.1 l.1).elim
  have visible : ∀ b ∈ payload r (bank N r H C a) x, Glimpse N r H C x b :=
    fun _ h => ((rel_pair.mp (payload_iff.mp h).2).2.2.resolve_left (fun e => xb e.1)).2
  by_cases light : Light N r H C x
  · obtain ⟨B,bm,nb,i⟩ := light
    have v := two d.rm hm
    have m := relation W pm bm v (fun b y => Has N r H y b)
      (hasTest W (parameter v 0).up.up (parameter v 1).up.up Slot.new Slot.new.up)
    refine compose_injections W pm bm (W.down d.rm tr) ?_ ?_
    · refine thin_relation W pm (d.ac _ bm) m ?_ ?_
      · intro b h
        obtain ⟨_,y,yr,k,l⟩ := visible b h
        have yb := (nb.2 _ yr).mpr k
        exact ⟨_,yb,rel_pair.mpr ⟨h,yb,l⟩⟩
      intro b c y l k
      exact label_unique d (payload_iff.mp (rel_pair.mp l).1).1
        (payload_iff.mp (rel_pair.mp k).1).1 (rel_pair.mp l).2.2 (rel_pair.mp k).2.2
    exact compose_injections W bm mc (W.down d.rm tr) i (identity_below W mc ct)
  exact identity_below W pm (fun _ h => (light (visible _ h).1).elim)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
end
