import ExtensionSigma1636

/-! Countable unions in a rectangle σ-algebra. The slice at a
nonconstant natural number must also be a set in that algebra. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)
  {K M : Obj U} {P Q : Name A → Name A → A}

def Good (K M : Obj U) (P : Name A → Name A → A) :=
  ∃ T ∈ M, ∀ x, obj U x ∈ K → ∀ y, obj U y ∈ K →
    (Edge T (obj U x) (obj U y) ↔ U.holds (P x y))

theorem Good.transfer {U : Ultra A} {K M : Obj U} (h : Good U K M P)
    (e : ∀ x y, U.holds (P x y) ↔ U.holds (Q x y)) : Good U K M Q := by
  obtain ⟨T,ht,h⟩ := h
  exact ⟨T,ht,fun x hx y hy => (h x hx y hy).trans (e x y)⟩

theorem Good.negate {U : Ultra A} {K M : Obj U} (h : Good U K M P)
    (hm : RectangleSigma K M) : Good U K M (fun x y => (P x y)ᶜ) := by
  obtain ⟨T,ht,h⟩ := h
  obtain ⟨S,hs,_,e⟩ := hm.complements T ht
  exact ⟨S,hs,fun x hx y hy => (e _ hx _ hy).trans
    ((not_congr (h x hx y hy)).trans (U.neg _).symm)⟩

theorem rect_good (hm : RectangleSigma K M) {f g : Name A → A}
    (hf : Stable f) (hg : Stable g) : Good U K M (fun x y => f x ⊓ g y) := by
  obtain ⟨X,rfl⟩ := onto U K
  let l := restrictSet X f
  let r := restrictSet X g
  have left : Sub (obj U l) (obj U X) := by
    intro a h
    obtain ⟨x,rfl⟩ := onto U a
    rw [mem_obj,show l = restrictSet X f from rfl,restrict_eq hf] at h
    exact U.up inf_le_left h
  have right : Sub (obj U r) (obj U X) := by
    intro a h
    obtain ⟨x,rfl⟩ := onto U a
    rw [mem_obj,show r = restrictSet X g from rfl,restrict_eq hg] at h
    exact U.up inf_le_left h
  refine ⟨_,hm.rectangles _ _ left right,fun x hx y hy => ?_⟩
  rw [Edge,pair_iff,mem_obj,mem_obj,show l = restrictSet X f from rfl,show r = restrictSet X g from rfl,
    restrict_eq hf,restrict_eq hg,both,both,both,and_iff_right ((mem_obj U).mp hx),
    and_iff_right ((mem_obj U).mp hy)]

theorem countable_good (hm : RectangleSigma K M) {d : Name A → Name A → Name A → A}
    (hi : ∀ x y, Stable (fun i => d i x y))
    (hx : ∀ i y, Stable (fun x => d i x y))
    (hy : ∀ i x, Stable (d i x))
    (h : ∀ i, obj U i ∈ naturals U → Good U K M (d i)) :
    Good U K M (fun x y => ⨆ n, d (num n) x y) := by
  obtain ⟨Z,hz⟩ := sections U K hi hx hy
  have hs (i : Obj U) (ii : i ∈ naturals U) : HasSet K M (Section Z i) := by
    obtain ⟨a,rfl⟩ := onto U i
    obtain ⟨T,ht,t⟩ := h a ii
    refine ⟨T,ht,hm.subsets _ ht,fun x xi y yi => ?_⟩
    obtain ⟨x,rfl⟩ := onto U x
    obtain ⟨y,rfl⟩ := onto U y
    exact (t _ xi _ yi).trans (hz _ ii _ xi _ yi).symm
  obtain ⟨T,ht,_,t⟩ := hm.unions Z hs
  refine ⟨T,ht,fun x xi y yi => (t _ xi _ yi).trans ?_⟩
  have q : (∃ i ∈ naturals U, Section Z i (obj U x) (obj U y)) ↔
      ∃ i ∈ naturals U, U.holds (d (onto U i).choose x y) := by
    refine exists_congr fun i => and_congr_right fun ii => ?_
    exact ((congrArg (fun j => Section Z j (obj U x) (obj U y))
      (onto U i).choose_spec.symm).to_iff).trans (hz _ (by rw [(onto U i).choose_spec];exact ii) _ xi _ yi)
  refine q.trans (exists_nat U (hi x y) fun i => ?_)
  have e := (eq_obj U).mp (onto U (obj U i)).choose_spec
  exact ⟨fun h => U.up (hi _ _ _ _) (U.meet e h),
    fun h => U.up (hi _ _ _ _) (U.meet (U.up (revN le_rfl) e) h)⟩
end IU.Model1636.Extension
