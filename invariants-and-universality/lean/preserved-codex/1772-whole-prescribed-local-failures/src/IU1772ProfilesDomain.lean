import IU1772ProfilesGraph
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {v₁ : El e → ZFSet.{u}}

theorem domains (W : Space M) (em : e ∈ M) (um : U ∈ M)
    (ev : Encoded M v₁) (s : ∀ j, v₁ j ⊆ prod e U)
    (m : ∀ j, domainOf e U (v₁ j) ∈ M) :
    Encoded M (fun i => domainOf e U (v₁ i)) := by
  obtain ⟨F,fm,v⟩ := Encoded.rows W em (W.prod em um) ev s
  have q : Matrix (prod e U) F v₁ := v
  obtain ⟨X,p⟩ := W.power em
  have u := (two em um).cons fm
  let A := pairSep (fun i z => ∀ x ∈ e, x ∈ z ↔ ∃ y ∈ U, pair i (pair x y) ∈ F) e X
  have am : A ∈ M := relation W em p.1 u _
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

def CommonSigns (t : ZFSet.{u}) (f : El e → ZFSet.{u}) (i j : El e) :=
  ∀ k ∈ e, ∀ x ∈ letters t, ∀ y ∈ letters t,
    pair k x ∈ f i → pair k y ∈ f j → pair k y ∈ f i

theorem signed_scheme (W : Space M) (h : Hyp M D L) (c : Capacity M n t e)
    (dt : D ∈ t) (hi : i ∈ D) (te : Next M t e)
    (ev : Encoded M v₁) (p : ∀ j, v₁ j ∈ Short M n (entries e t)) :
    Scheme M t e (CommonSigns t v₁) := by
  have u := letters_size W h c dt hi te
  have idx := indexed_below W c.upper.idx u.1 u.2
  have s (j) := (short_iff.mp (p j)).1
  have b (j) : SmallIn M t (v₁ j) := by
    obtain ⟨k,m,l⟩ := (short_iff.mp (p j)).2.2
    exact ⟨_,c.lower.rt.1.1.1 _ c.lower.nt _ m,l⟩
  have a (j) := domain_size W h c idx (Encoded.mem W ev j) (s j) (b j)
  have enc := domains W c.upper.tm u.1 ev s (fun j => (a j).1)
  obtain ⟨C,R,q,m,f,l⟩ := row_scheme W h c dt hi u enc ev
    (fun _ _ y => (mem_sep.mp y).1) s (fun j => (a j).2) b
  refine ⟨C,R,q,m,f,?_⟩
  intro z hz nz cf cl
  obtain ⟨k,kz,r⟩ := l z hz nz cf cl
  refine ⟨_,kz,?_⟩
  intro v vz kv j jz w d de x xt y yt m n
  exact (r v vz kv j jz w d (mem_sep.mpr ⟨de,x,xt,m⟩)
    (mem_sep.mpr ⟨de,y,yt,n⟩) y yt).mpr n
end MixedBV.Ground.Relative.Native.Signed.Fusion.Profiles
end
