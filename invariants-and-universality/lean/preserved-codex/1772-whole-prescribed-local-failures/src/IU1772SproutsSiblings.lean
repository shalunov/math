import IU1772SproutsSlots
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


variable (d : Stock N r O t k Y Z) (mkp : Marking N r O t D F P U A H K)
include mkp
include d

theorem permitted (pr : pair y x ∈ P) (ne : x ≠ y) (a : pair x s ∈ H)
    (u : pair y z ∈ H) (v : pair y m ∈ K) : Permit N r k s m z := by
  obtain ⟨f,fm,c,i,it,l,rfl⟩ := mkp.read _ _ a
  have W := d.space
  have xr := (pair_mem_prod.mp (mkp.pf.1 pr)).2
  obtain ⟨b,br,g,e⟩ := mkp.nums.entries _ xr
  refine ⟨_,W.down (tmem d) it,_,W.down d.py.1 (links_in d mkp.pm fm),_,
    W.down d.pz.1 (labels_in d mkp.nums fm),rfl,?_⟩
  rcases ink_read mkp pr e ne v with ⟨h,rfl⟩|⟨h,j⟩
  · have lt := (is_light d.toCut mkp.nums br e (count_entry W mkp.nums e) mkp.dm xr).mpr h
    exact .inl ⟨fun ⟨w,t,_⟩ => notMem_empty w t,low_direction mkp pr ne lt c l u⟩
  exact .inr ⟨b,br,high_state d mkp c l e xr br h,
    (pair_mem_prod.mp ((mkp.nums.value _ _ _ e).2.2.1.1 j)).2⟩

theorem siblings (pr : pair y x ∈ P) (pr' : pair w x ∈ P) (ne : x ≠ y) (ne' : x ≠ w)
    (u : pair y z ∈ H) (v : pair y m ∈ K) (u' : pair w z ∈ H) (v' : pair w m ∈ K) :
    y = w := by
  have xr := (pair_mem_prod.mp (mkp.pf.1 pr)).2
  obtain ⟨b,br,g,e⟩ := mkp.nums.entries _ xr
  by_cases h : t ∈ b
  · have a := ((ink_read mkp pr e ne v).resolve_left fun l => l.1 h).2
    have b := ((ink_read mkp pr' e ne' v').resolve_left fun l => l.1 h).2
    exact (mkp.nums.value _ _ _ e).2.2.2 _ _ _ a b
  have lt := (is_light d.toCut mkp.nums br e (count_entry d.space mkp.nums e) mkp.dm xr).mpr h
  obtain ⟨f,c⟩ := mkp.chart.charts _ xr
  obtain ⟨i,_,l,q⟩ := neighbor_slot mkp pr ne lt c u
  obtain ⟨j,_,l',q'⟩ := neighbor_slot mkp pr' ne' lt c u'
  have eq := (pair_inj.mp (q.symm.trans q')).1
  exact (mkp.chart.maps _ _ c).2 _ _ _ (eq ▸ l) l'

theorem low_complete (xr : x ∈ r) (lt : Light N r D t x) (a : pair x s ∈ H)
    (e : Permit N r k s m z) (hf : IsFunc r (states t Y Z) H) :
    ∃ y ∈ r, pair y x ∈ P ∧ x ≠ y ∧ pair y z ∈ H ∧ pair y m ∈ K := by
  obtain ⟨f,_,c,i,_,l,rfl⟩ := mkp.read _ _ a
  obtain ⟨b,br,g,w⟩ := mkp.nums.entries _ xr
  have j := (is_light d.toCut mkp.nums br w (count_entry d.space mkp.nums w) mkp.dm xr).mp lt
  rcases permit_read e with ⟨rfl,u,_,h,rfl⟩|⟨b',_,h,_⟩
  · obtain ⟨_,_,v,_,y,yr,o,q,ne,pr⟩ := rel_pair.mp h
    have eq := (mkp.chart.maps _ _ c).2 _ _ _ o l
    subst v
    obtain ⟨m,rn,_⟩ := mkp.kf.2 _ yr
    have ev := ((ink_read mkp pr w ne rn).resolve_right fun b => j b.1).2
    subst m
    obtain ⟨z,zn,_⟩ := hf.2 _ yr
    obtain ⟨j,_,s,eq⟩ := neighbor_slot mkp pr ne lt c zn
    have tu := single_value (mkp.chart.maps _ _ c).1 s q
    subst j
    subst z
    exact ⟨y,yr,pr,ne,zn,rn⟩
  obtain ⟨eq,hh⟩ := label_exact mkp c l w h.2.2.1
  exact (j (eq ▸ hh)).elim

end MixedBV.Ground.Relative.Native.Signed.Fusion.Sprouts
end
