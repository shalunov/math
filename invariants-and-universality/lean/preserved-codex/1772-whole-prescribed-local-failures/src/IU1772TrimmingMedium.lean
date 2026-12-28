import IU1772TrimmingSingle
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def AtKey (N L u j : ZFSet.{u}) :=
  ∃ a ∈ N, ∃ y ∈ N, ∃ q ∈ N, ∃ i ∈ N, u = copy a y q i ∧ pair (pair y q) j ∈ L

theorem atKey_read (g : AtKey N L (copy b x s i) j) : pair (pair x s) j ∈ L := by
  obtain ⟨_,_,_,_,_,_,_,_,eq,l⟩ := g
  obtain ⟨rfl,rfl,rfl,rfl⟩ := copy_eq.mp eq
  exact l

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d

theorem bounded_keys (up : copy b x s i ∈ P) (v₁ : Info N x b v) (vb : v ∈ b)
    (cut : CutAt N r k Δ T b c) :
    Below N (payload P E (copy b x s i)) i := by
  have W := d.space
  have tr : Transitive N := fun _ h _ l => W.down h l
  obtain ⟨bb,_,_,ib,_⟩ := metadata d up
  obtain ⟨L,h⟩ := d.led.maps _ bb
  have lm := (field_mem tr (W.down d.led.jm h)).2
  have im := W.down (W.down (bands_mem d.toCut) bb) ib
  have m := neighbor_mem d up
  have v := two lm im
  have e := relation W m im v (AtKey N L)
    (Test.ex (Test.ex (Test.ex (Test.ex (Test.and (copyTest W Slot.new.up.up.up Slot.new.up.up Slot.new.up Slot.new Slot.new.up.up.up.up.up) (locTest W (parameter v 0).up.up.up.up.up.up Slot.new.up.up Slot.new.up Slot.new.up.up.up.up))))))
  refine thin_relation W m (d.ac _ im) e ?_ ?_
  · intro u k
    obtain ⟨p,l⟩ := payload_iff.mp k
    obtain ⟨a,y,q,j,rfl⟩ := unpack_copy d p
    obtain ⟨w,_,t⟩ := (metadata d p).2.2.2.2.1
    obtain ⟨M,_,f,m,g,r⟩ := (tag d up p v₁ t l cut vb).1
    have eq := d.led.unique _ _ _ f h
    subst M
    obtain ⟨a,y,q,j⟩ := copy_mem W (W.down (pm d) p)
    exact ⟨_,g,rel_pair.mpr ⟨k,g,_,a,_,y,_,q,_,j,rfl,r⟩⟩
  intro u z n a e
  obtain ⟨k,_,f⟩ := rel_pair.mp a
  obtain ⟨g,_,o⟩ := rel_pair.mp e
  obtain ⟨u',l⟩ := payload_iff.mp k
  obtain ⟨z',m⟩ := payload_iff.mp g
  obtain ⟨a,y,q,j,rfl⟩ := unpack_copy d u'
  obtain ⟨a',y',q',j',rfl⟩ := unpack_copy d z'
  have eq := (d.led.index _ _ _ cut h).2 _ _ _ (atKey_read f) (atKey_read o)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  obtain ⟨w,_,p⟩ := (metadata d u').2.2.2.2.1
  obtain ⟨w',_,p'⟩ := (metadata d z').2.2.2.2.1
  obtain ⟨rfl,rfl⟩ := info_unique p p'
  rw [(tag d up u' v₁ p l cut vb).2.1,(tag d up z' v₁ p m cut vb).2.1]

theorem medium (up : copy b x s i ∈ P) (v₁ : Info N x b v) (vb : v ∈ b)
    (cut : CutAt N r k Δ T b c) (no : v ∉ c) :
    Below N (payload P E (copy b x s i)) v := by
  obtain ⟨a,_,w,l⟩ := id cut
  have bnd := bounded_keys d up v₁ vb cut
  have bm := d.space.down d.rm w.1
  have ib := (metadata d up).2.2.2.1
  rcases (d.covered _ _ _ w l).pick with ca|cb
  · subst c
    have o := w.2.2.2.2.1.1
    have av : a ⊆ v := by
      rcases o.2.2 _ w.2.2.2.1 _ vb with t|t|t
      · exact o.2.1 _ vb _ t
      · exact t ▸ (fun _ h => h : a ⊆ a)
      exact (no t).elim
    have W := d.space
    have am := W.down bm w.2.2.2.1
    exact compose_injections W (neighbor_mem d up) (W.down bm ib) (W.down bm vb) bnd
      (compose_injections W (W.down bm ib) am (W.down bm vb)
        (previous W bm w.2.2.2 ib) (identity_below W am av))
  exact (no (cb.symm ▸ vb)).elim

end MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
end
