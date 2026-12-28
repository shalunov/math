import IU1772TrimmingRule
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

theorem copy_mem (W : Space N) (h : copy b x s i ∈ N) : b ∈ N ∧ x ∈ N ∧ s ∈ N ∧ i ∈ N := by
  have tr : Transitive N := fun _ u _ k => W.down u k
  obtain ⟨bm,k⟩ := field_mem tr h
  obtain ⟨m,l⟩ := field_mem tr k
  exact ⟨bm,(field_mem tr m).1,(field_mem tr m).2,l⟩

theorem bond_read (p : Bond N r k Δ T J H (copy b x s i) (copy a y q j)) :
    MatchAt N r k Δ T J H b x s i a y q j := by
  obtain ⟨_,_,_,_,_,_,_,_,e,_,_,_,_,_,_,_,_,g,h⟩ := p
  obtain ⟨rfl,rfl,rfl,rfl⟩ := copy_eq.mp e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := copy_eq.mp g
  exact h

structure Build (N r O t k Δ T U I X H J Y P E : ZFSet.{u}) : Prop extends
    Atlas N r O t k Δ T U I where
  cv : Canvas N r k X H
  led : Ledger N r k Δ T X J
  py : Pow N X Y
  vertices : P = copies N r k Δ T X Y
  edges : E = trimEdges N r k Δ T J H P

theorem build (d : Atlas N r O t k Δ T U I) (cv : Canvas N r k X H) :
    ∃ J Y P E, Build N r O t k Δ T U I X H J Y P E := by
  obtain ⟨Y,p⟩ := d.space.power cv.xm
  obtain ⟨J,l⟩ := ledger d cv p
  exact ⟨_,_,_,_,d,cv,l,p,rfl,rfl⟩

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d

theorem pcnt : Counted N r k P := by
  rw [d.vertices]
  exact copy_counts d.toAtlas d.cv d.py

theorem em : E ∈ N := by
  rw [d.edges]
  exact trim_mem d.toAtlas d.cv d.led (pcnt d).xm

theorem unpack_copy (p : u ∈ P) :
    ∃ b x s i, u = copy b x s i := copy_view (d.vertices ▸ p)

theorem metadata (p : copy b x s i ∈ P) :
    b ∈ bands N r k ∧ x ∈ X ∧ s ∈ Y ∧ i ∈ b ∧ (∃ v ∈ r, Info N x b v) ∧
      ∃ c ∈ r, CutAt N r k Δ T b c ∧ s ∈ Keys.stock N X b c :=
  copy_data (d.vertices ▸ p)

theorem neighbors_iff (u : copy b x s i ∈ P) (v : copy a y q j ∈ P) :
    pair (copy b x s i) (copy a y q j) ∈ E ↔ MatchAt N r k Δ T J H b x s i a y q j := by
  rw [d.edges,trimEdges,rel_pair]
  refine ⟨fun h => bond_read h.2.2,?_⟩
  intro e
  have W := d.space
  obtain ⟨bm,xm,sm,im⟩ := copy_mem W (W.down (pcnt d).xm u)
  obtain ⟨am,ym,qm,jm⟩ := copy_mem W (W.down (pcnt d).xm v)
  exact ⟨u,v,b,bm,x,xm,s,sm,i,im,rfl,a,am,y,ym,q,qm,j,jm,rfl,e⟩

theorem trim_simple : Simple P E := by
  have sub : E ⊆ prod P P := by rw [d.edges]; exact rel_sub
  refine ⟨fun _ h => mem_prod.mp (sub h),?_⟩
  intro u up
  obtain ⟨b,x,s,i,rfl⟩ := unpack_copy d up
  have hx := (metadata d up).2.1
  refine ⟨fun e => (d.cv.simple.2 _ hx).1 ((neighbors_iff d up up).mp e).1,?_⟩
  intro v vp
  obtain ⟨a,y,q,j,rfl⟩ := unpack_copy d vp
  have hy := (metadata d vp).2.1
  have sym := (d.cv.simple.2 _ hx).2 _ hy
  rw [neighbors_iff d up vp,neighbors_iff d vp up]
  exact ⟨fun ⟨e,t,m,w,n,k,l,f,g⟩ => ⟨sym.mp e,w,n,t,m,l,k,g,f⟩,
    fun ⟨e,t,m,w,n,k,l,f,g⟩ => ⟨sym.mpr e,w,n,t,m,l,k,g,f⟩⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
end
