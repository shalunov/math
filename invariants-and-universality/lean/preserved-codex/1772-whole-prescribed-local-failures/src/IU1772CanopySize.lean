import IU1772CanopyUnion
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


theorem prior (ia : Initial N a) (ic : Initial N c) (a₁ : Next N a b) (c₁ : Next N c b) : a = c := by
  rcases a₁.2.1.1.2.2 _ a₁.1 _ c₁.1 with l|l|l
  · exact (a₁.2.2 _ c₁.1 ⟨l,ic⟩).elim
  · exact l
  exact (c₁.2.2 _ a₁.1 ⟨l,ia⟩).elim

theorem next_short (s : Size N b) (p : Size N a) (j : Next N a b)
    (h : Histories.Narrow N a) (xm : X ∈ N) (bound : Below N X b) :
    Below N (Short N a X) b := by
  have W := s.space
  refine small_cover s p.bm (s.inf.1.1.1 _ j.1) xm bound ?_
  intro k kb U um l
  have u := compose_injections W um (W.down s.bm kb) p.bm l (previous W s.bm j kb)
  exact compose_injections W (short_mem W p.bm um) p.bm s.bm (full p h um u)
    (identity_below W p.bm (s.inf.1.1.1 _ j.1))

structure Roof (N a b c : ZFSet.{u}) : Prop where
  top : Size N b
  mid : Size N c
  base : Infinite N a
  ab : Next N a b
  pick : c = a ∨ c = b
  room : ∀ X ∈ N, Below N X b → Below N (Short N c X) b

def Band (N r k a b : ZFSet.{u}) :=
  b ∈ r ∧ Infinite N a ∧ Sub k a ∧ Next N a b

def ChoiceAt (D T a b c : ZFSet.{u}) :=
  (RangeAt D T b ∧ c = a) ∨ (¬ RangeAt D T b ∧ c = b)

theorem roof (d : PaletteBound.Cut N r O t k) (od : OrdinalSet D)
    (sc : Scale N D L V) (tr : JumpRow N D L V T) (ar : ArithmeticPart N D V)
    (w : Band N r k a b) (l : ChoiceAt D T a b c) : Roof N a b c := by
  obtain ⟨br,ia,_,j⟩ := w
  have W := d.space
  have bm := W.down d.rm br
  have al := d.sing.1.1.1.1 _ br _ j.1
  have ib := next_inf ia j
  obtain ⟨b',_,j',rb⟩ := d.successors _ al ia
  have eq := next_unique j' j
  subst b'
  have s : Size N b := ⟨W,d.ac,bm,ib,rb,d.sq _ br ib⟩
  rcases l with ⟨⟨i,hi,e⟩,ca⟩|⟨no,cb⟩
  · subst c
    obtain ⟨x,v,_⟩ := sc.1.1.2 _ hi
    have xl := (pair_mem_prod.mp (sc.1.1.1 v)).2
    have ax := (tr.2.2 _ hi _ xl v _ (pair_mem_prod.mp (tr.2.1.1 e)).2).mp e
    have rx := (sc.1.2.1 _ hi _ xl v).2
    have eq := prior rx.1 ia.1 ax j
    subst x
    have p : Size N a := ⟨W,d.ac,W.down d.rm al,ia,rx,d.sq _ al ia⟩
    have avoid : ¬RangeAt D T a := by
      rintro ⟨m,hm,h⟩
      obtain ⟨y,u,_⟩ := sc.1.1.2 _ hm
      have l := (tr.2.2 _ hm _ (pair_mem_prod.mp (sc.1.1.1 u)).2 u _
        (pair_mem_prod.mp (tr.2.1.1 h)).2).mp h
      exact range_gap od sc l ⟨m,hm,u⟩ ⟨i,hi,v⟩
    have n := Histories.narrow W p.bm ia p.sq d.digits
      (exception_free W p.bm ia ar tr avoid sc.1.1)
    exact ⟨s,p,ia,j,.inl rfl,fun _ m q => next_short s p j n m q⟩
  subst c
  have n := Histories.narrow W bm ib s.sq d.digits (exception_free W bm ib ar tr no sc.1.1)
  exact ⟨s,s,ia,j,.inr rfl,fun _ m q => full s n m q⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
end
