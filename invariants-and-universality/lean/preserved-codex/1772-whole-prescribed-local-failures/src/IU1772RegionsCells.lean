import IU1772RegionsJoin
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M}

theorem compress_cells (W : Space M) (ac : Indexing M) (tm : t ∈ M) (nt : Next M n t)
    (cc : ChainCondition P t) (xm : X ∈ M) (fm : F ∈ M) :
    ∃ K ∈ M, (∀ x ∈ X, Below M (payload P.carrier K x) n) ∧
      (∀ x ∈ X, ∀ p : P.Conditions, pair x p.val ∈ K → Hit P.carrier P.orderCode F x p.val) ∧
      ∀ G : Set P.Conditions, Generic P G → ∀ x ∈ X, Flips.Seen P G K x ↔ Flips.Seen P G F x := by
  obtain ⟨Y,py⟩ := W.power P.carrier_mem
  let v := ((two P.carrier_mem P.order_mem).cons (W.down tm nt.1)).cons fm
  let r := Roster.Covers M P.carrier P.orderCode n F
  have rm : pairSep r X Y ∈ M := relation W xm py.1 v _ (Roster.coversTest W (parameter v 2).up.up
    (parameter v 3).up.up (parameter v 1).up.up (parameter v 0).up.up Slot.new.up Slot.new)
  have ex (x) (k : x ∈ X) : ∃ A ∈ Y, r x A := by
    let Z := ZFSet.sep (Hit P.carrier P.orderCode F x) P.carrier
    have u := v.cons (W.down xm k)
    have zm : Z ∈ M := sep_mem W P.carrier_mem u _ (hitTest W
      (parameter u 3) (parameter u 4) (parameter u 1) (parameter u 0) input)
    have zs : Z ⊆ P.carrier := fun _ m => (mem_sep.mp m).1
    obtain ⟨A,am,b,s,_,l⟩ := maximal_exists W (ac _ P.carrier_mem) tm nt cc zm zs
    exact ⟨A,(py.2 _).mpr ⟨am,fun _ m => zs (s m)⟩,b,fun _ m => (mem_sep.mp (s m)).2,
      fun p h w => l p (mem_sep.mpr ⟨h,w⟩)⟩
  obtain ⟨D,dm,fn,good⟩ := internal_choice W ac xm py.1 rm ex
  let K := pairSep (fun x p => ∃ A ∈ Y, pair x A ∈ D ∧ p ∈ A) X P.carrier
  have u := two dm py.1
  have km : K ∈ M := relation W xm P.carrier_mem u _ (Test.someIn W (parameter u 1).up.up
    ((Test.edge W Slot.new.up.up Slot.new (parameter u 0).up.up.up).and
      (Test.mem Slot.new.up Slot.new)))
  have all (x) (k : x ∈ X) : r x (payload P.carrier K x) := by
    obtain ⟨A,l,uniq⟩ := fn.2 _ k
    have ay := (pair_mem_prod.mp (fn.1 l)).2
    have s := ((py.2 _).mp ay).2
    have eq : payload P.carrier K x = A := by
      apply ZFSet.ext
      intro p
      rw [payload_iff,rel_pair]
      constructor
      · rintro ⟨_,_,_,B,_,b,y⟩
        exact uniq _ b ▸ y
      exact fun p => ⟨s p,k,s p,A,ay,l,p⟩
    rw [eq]
    exact good _ _ l
  refine ⟨_,km,fun x k => (all _ k).1,fun x k p l =>
    (all _ k).2.1 _ (payload_iff.mpr ⟨p.property,l⟩),?_⟩
  intro G gen x hx
  have y := reads_cell W (payload_mem' W P.carrier_mem km (W.down xm hx))
    (fun _ h => (payload_iff.mp h).1) (all _ hx) gen
  exact Iff.trans (exists_congr fun (p : P.Conditions) => and_congr_right fun _ =>
    (payload_iff.trans (and_iff_right p.property)).symm) y
end MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
end
