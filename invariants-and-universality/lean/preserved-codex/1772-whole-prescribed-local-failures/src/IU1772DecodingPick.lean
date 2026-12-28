import IU1772DecodingOmit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem repack (W : Space N) (nm : n ∈ N) (cm : P.carrier ∈ N) (it : Indexed N t)
    (um : U ∈ N) (fn : IsFunc X t F) (s : n ⊆ X)
    (read : ∀ z ∈ n, ∀ y ∈ t, pair z y ∈ F ↔ ∃ q ∈ G, pair (pair z y) q.val ∈ U) :
    ∃ L ∈ N, Single L ∧ ∀ z ∈ n, ∀ y ∈ t,
      pair z y ∈ F ↔ ∃ q ∈ G, pair (pair z q.val) y ∈ L := by
  let R := pairSep (fun a y => Field a fun z q => pair (pair z y) q ∈ U) (prod n P.carrier) t
  let v := two um cm
  have m : R ∈ N := relation W (W.prod nm cm) it.1 v _
    (fieldTest (fun _ k _ l => W.down k l) Slot.new.up
      (fun (a : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) z q => pair (pair z a.1) q ∈ U)
      (tripleTest W Slot.new.up Slot.new.up.up Slot.new (parameter v 0).up.up.up.up))
  obtain ⟨L,l,u,k,h⟩ := choose_relation W (W.prod nm cm) it m
  refine ⟨_,l,u,?_⟩
  intro z zn y yt
  constructor
  · intro b
    obtain ⟨q,d,w⟩ := (read _ zn _ yt).mp b
    have a := pair_mem_prod.mpr (And.intro zn q.property)
    obtain ⟨j,jt,p⟩ := h _ a _ yt (rel_pair.mpr ⟨a,yt,field_pair.mpr w⟩)
    have e := (read _ zn _ jt).mpr ⟨q,d,(field_pair (φ := fun z q => pair (pair z j) q ∈ U)).mp (rel_pair.mp (k _ _ p)).2.2⟩
    exact ⟨_,d,(fn.2 z (s zn)).unique e b ▸ p⟩
  rintro ⟨q,d,w⟩
  exact (read _ zn _ yt).mpr ⟨_,d,(field_pair (φ := fun z q => pair (pair z y) q ∈ U)).mp (rel_pair.mp (k _ _ w)).2.2⟩

theorem exact_selection {Q : InternalForcing N} {H' : Set Q.Conditions}
    (k : Single L) (l : (∀ y ∈ t, Flips.Seen Q H' K (pair x y) → pair x y ∈ L) ∧
      ((∃ y ∈ t, pair x y ∈ L) → ∃ y ∈ t, Flips.Seen Q H' K (pair x y))) (yt : y ∈ t) :
    pair x y ∈ L ↔ Flips.Seen Q H' K (pair x y) := by
  refine ⟨fun h => ?_,l.1 _ yt⟩
  obtain ⟨a,m,u⟩ := l.2 ⟨_,yt,h⟩
  rw [k _ _ _ h (l.1 _ m u)]
  exact u
end MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
end
