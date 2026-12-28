import IU1772ObservationsEnvelope
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {v₁ : El t → ZFSet.{u}}

theorem active_codes (W : Space M) (tm : t ∈ M) (em : e ∈ M) (um : U ∈ M)
    (ev : Encoded M v₁) (s : ∀ j, v₁ j ⊆ prod e U)
    (m : ∀ j, domainOf e U (v₁ j) ∈ M) :
    Encoded M (fun i => domainOf e U (v₁ i)) := by
  obtain ⟨F,fm,v⟩ := Encoded.rows W tm (W.prod em um) ev s
  have q : Matrix (prod e U) F v₁ := v
  obtain ⟨X,p⟩ := W.power em
  have u := (two em um).cons fm
  let A := pairSep (fun i z => ∀ x ∈ e, x ∈ z ↔ ∃ y ∈ U, pair i (pair x y) ∈ F) t X
  have am : A ∈ M := relation W tm p.1 u _
    (Test.every W (parameter u 1).up.up ((Test.mem Slot.new Slot.new.up).iff
      (Test.someIn W (parameter u 2).up.up.up
        (markTest W Slot.new.up.up.up Slot.new.up Slot.new (parameter u 0).up.up.up.up))))
  refine ⟨_,am,?_⟩
  intro i z
  have d (x) (xe : x ∈ e) :
      x ∈ domainOf e U (v₁ i) ↔ ∃ y ∈ U, pair i.val (pair x y) ∈ F :=
    mem_sep.trans ((and_iff_right xe).trans (exists_congr fun _ => and_congr_right
      fun l => q.read i (pair_mem_prod.mpr ⟨xe,l⟩)))
  rw [rel_pair,and_iff_right i.property,p.2]
  constructor
  · rintro ⟨⟨_,l⟩,r⟩
    apply ZFSet.ext
    intro x
    exact ⟨fun h => (d _ (l h)).mpr ((r _ (l h)).mp h),fun h =>
      (r _ (mem_sep.mp h).1).mpr ((d _ (mem_sep.mp h).1).mp h)⟩
  rintro rfl
  exact ⟨⟨m i,fun _ h => (mem_sep.mp h).1⟩,d⟩


theorem keys_small (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (ix : Indexed M (letters t)) (k : f ∈ Short M n (entries e t)) :
    domainOf e (letters t) f ∈ M ∧ SmallIn M n (domainOf e (letters t) f) := by
  obtain ⟨s,fm,sm⟩ := short_iff.mp k
  have u := domain_size W h c ix fm s (show SmallIn M t f from by
    obtain ⟨i,l,r⟩ := sm
    exact ⟨_,c.lower.rt.1.1.1 _ c.lower.nt _ l,r⟩)
  let A := domainOf e (letters t) f
  have idx := Indexed.sub W (Indexed.product W h (c.index W) ix) fm s
  let R := pairSep (fun x p => ∃ y ∈ letters t, p = pair x y) A f
  have v := two ix.1 fm
  have rm : R ∈ M := relation W u.1 fm v _
    (Test.someIn W (parameter v 0).up.up (Test.pairIs W Slot.new.up.up Slot.new Slot.new.up))
  have l := thin_relation W u.1 idx rm (by
    intro x k
    obtain ⟨_,y,j,r⟩ := mem_sep.mp k
    exact ⟨_,r,rel_pair.mpr ⟨k,r,_,j,rfl⟩⟩) (by
    intro x y z p q
    obtain ⟨_,_,_,_,l⟩ := rel_pair.mp p
    obtain ⟨_,_,_,_,r⟩ := rel_pair.mp q
    exact (pair_inj.mp (l.symm.trans r)).1)
  exact ⟨u.1,along W c.lower.idx.1 u.1 fm l sm⟩

theorem labels_small (W : Space M) (hn : n ∈ M) (it : t ∈ M)
    (jm : J ∈ M) (inj : Injects b t J)
    (idx : Indexed M A) (ab : A ⊆ b) (sa : SmallIn M n A) :
    SmallIn M n (collect t A J) := by
  have m := collect_mem W it idx.1 jm
  let R := pairSep (fun x y => pair y x ∈ J) (collect t A J) A
  have r : R ∈ M := relation W m idx.1 (two jm hn) _
    (Test.edge W Slot.new Slot.new.up (parameter (two jm hn) 0).up.up)
  refine along W hn m idx.1 (thin_relation W m idx r ?_ ?_) sa
  · intro x hx
    obtain ⟨_,y,k,l⟩ := collect_iff.mp hx
    exact ⟨y,k,rel_pair.mpr ⟨hx,k,l⟩⟩
  exact fun _ _ _ s k => (inj.1.2 _ (ab (rel_pair.mp s).2.1)).unique
    (rel_pair.mp s).2.2 (rel_pair.mp k).2.2
end MixedBV.Ground.Relative.Native.Signed.Fusion.Observations
end
