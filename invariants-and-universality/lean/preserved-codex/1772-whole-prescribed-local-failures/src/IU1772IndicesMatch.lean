import IU1772TuplesProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Indices
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Matched (A G R a x : ZFSet.{u}) :=
  (∀ b ∈ A, ∀ p ∈ G, pair b p ∈ a → ∃ y ∈ x, pair b y ∈ R) ∧
  ∀ y ∈ x, ∃ b ∈ A, ∃ p ∈ G, pair b p ∈ a ∧ pair b y ∈ R

def Bisim (A G U R : ZFSet.{u}) :=
  ∀ a ∈ A, ∀ x ∈ U, pair a x ∈ R → Matched A G R a x

def table (N A G U : ZFSet.{u}) :=
  pairSep (fun a x => ∃ R ∈ N, Bisim A G U R ∧ pair a x ∈ R) A U

variable {α : Type (u+1)} {ctx : Env N α} {d l m s v : α → ZFSet.{u}}

def matchTest (W : Space N) (a : Slot ctx d) (g : Slot ctx l) (r : Slot ctx m)
    (x : Slot ctx s) (y : Slot ctx v) :
    Test ctx (fun z => Matched (d z) (l z) (m z) (s z) (v z)) :=
  (Test.every W a (Test.every W g.up
    ((Test.edge W Slot.new.up Slot.new x.up.up).imp
      (Test.someIn W y.up.up (Test.edge W Slot.new.up.up Slot.new r.up.up.up))))).and
    (Test.every W y (Test.someIn W a.up (Test.someIn W g.up.up
      ((Test.edge W Slot.new.up Slot.new x.up.up.up).and
        (Test.edge W Slot.new.up Slot.new.up.up r.up.up.up)))))

def bisimTest (W : Space N) (a : Slot ctx d) (g : Slot ctx l) (u : Slot ctx m)
    (r : Slot ctx s) :
    Test ctx (fun z => Bisim (d z) (l z) (m z) (s z)) :=
  Test.every W a (Test.every W u.up
    ((Test.edge W Slot.new.up Slot.new r.up.up).imp
      (matchTest W a.up.up g.up.up r.up.up Slot.new.up Slot.new)))

theorem table_mem (W : Space N) (am : A ∈ N) (gm : g ∈ N) (um : U ∈ N) :
    table N A g U ∈ N := by
  let v := (two am gm).cons um
  exact relation W am um v _
    ((bisimTest W (parameter v 1).up.up.up (parameter v 2).up.up.up
      (parameter v 0).up.up.up Slot.new).and (Test.edge W Slot.new.up.up Slot.new.up Slot.new)).ex

theorem Matched.grow (m : Matched A g R a x) (s : R ⊆ F) : Matched A g F a x := by
  constructor
  · intro b h p k l
    obtain ⟨y,v,r⟩ := m.1 b h p k l
    exact ⟨_,v,s r⟩
  intro y v
  obtain ⟨b,h,p,k,l,r⟩ := m.2 y v
  exact ⟨_,h,_,k,l,s r⟩

theorem maximal (s : Transitive U) :
    Bisim A g U (table N A g U) := by
  intro a ha x hx p
  obtain ⟨_,_,R,rm,b,k⟩ := rel_pair.mp p
  have m := b a ha x hx k
  have lift (z) (hz : z ∈ A) (y) (hy : y ∈ x) (h : pair z y ∈ R) :
      pair z y ∈ table N A g U :=
    rel_pair.mpr ⟨hz,s _ hx hy,_,rm,b,h⟩
  constructor
  · intro z hz p hp l
    obtain ⟨y,v,r⟩ := m.1 z hz p hp l
    exact ⟨_,v,lift _ hz _ v r⟩
  intro y v
  obtain ⟨z,hz,p,hp,l,r⟩ := m.2 y v
  exact ⟨_,hz,_,hp,l,lift _ hz _ v r⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Indices
end
