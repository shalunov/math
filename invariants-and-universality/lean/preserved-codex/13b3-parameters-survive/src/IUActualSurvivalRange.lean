import IUActualSurvivalAmbient
import IUActualSurvivalRealization
import IUActualSurvivalHullSet

/-!
The term range as a genuine set. The definition uses a single bounded
elementary level above the entire block. No parameters except the fixed
segment and the members of the selected block can be used as arguments.
-/
noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}

variable {δ : Ordinal.{u}} {A S : ZFSet.{u}} {I : Type*}

theorem generated_eq (h : Points θ A C) (hd : C b.toZFSet)
    (F : Selectors A (levels A θ)) (ρ : Letter A c I → ↥(levels A θ))
    (sub : S ⊆ levels A b) (cover : ∀ z, z ∈ S ↔ ∃ i, (ρ i).val = z) :
    generated ρ = definableHull A (levels A b) S := by
  let e := (h.2.2 _ hd).1
  let up := inclusion e.choose
  have z (i : Letter A c I) := (cover _).mpr ⟨i,rfl⟩
  let l (i : Letter A c I) : levels A b := ⟨_,sub (z i)⟩
  have read {n : ℕ} (φ : language.Formula (Fin (n+1))) (v : Fin n → ↥(levels A b))
      (y : levels A b) :
      @Formula.Realize language _ (structureOn A (levels A θ)) _ φ
        (Fin.cons (up y) (up ∘ v)) ↔
      @Formula.Realize language _ (structureOn A (levels A b)) _ φ (Fin.cons y v) := by
    have t := e.choose_spec φ (Fin.cons y v)
    rw [Fin.comp_cons] at t
    exact t
  apply ZFSet.ext
  intro x
  rw [mem_generated,definableHull,ZFSet.mem_sep]
  constructor
  · rintro ⟨t,rfl⟩
    have low := h.closed_graph hd t.valid (ρ ∘ t.slots) (fun i => sub (z _))
    refine ⟨low,t.arity,t.graph,l ∘ t.slots,fun i => z _,fun y => ?_⟩
    exact (read _ _ y).symm.trans ((t.valid (ρ ∘ t.slots) (up y)).trans Subtype.ext_iff)
  · rintro ⟨hx,n,φ,v,allowed,unique⟩
    let w := up ∘ v
    have used (i : Fin n) : (w i).val ∈ generated ρ := by
      obtain ⟨j,r⟩ := (cover _).mp (allowed i)
      exact r ▸ letter_mem ρ j
    have hv := generated_pick F ρ φ w used
    obtain ⟨ψ,graph⟩ := F.graph φ
    have low := h.closed_graph hd (φ := ψ) (f := F.pick φ) graph w (fun i => (v i).prop)
    have ok := F.spec φ w ⟨_,(read φ v ⟨_,hx⟩).mpr ((unique _).mpr rfl)⟩
    have eq : (F.pick φ w).val = x := (unique ⟨_,low⟩).mp ((read φ v _).mp ok)
    exact mem_generated.mp (eq ▸ hv)

theorem generated_mem (h : Points θ A C) (hc : C c.toZFSet)
    (F : Selectors A (levels A θ)) {f : Set.Iio δ → Ordinal.{u}}
    (hf : ∀ i, C (f i).toZFSet) (bound : ∃ t < θ, ∀ i, f i < t)
    (W : World.{u}) (eq : W.θ = θ) (lev : W.level = levels)
    (hA : A ∈ W.X) (hr : blockImage f ∈ W.X) :
    generated (letterValue h hc hf) ∈ W.X := by
  obtain ⟨t,ht,q⟩ := bound
  obtain ⟨d,hd,le,pt⟩ := h.2.1 _ (max_lt ht (h.lt hc))
  have stage (j : Ordinal.{u}) (hj : j < θ) : levels A j ∈ W.X := by
    rw [←eq] at hj
    rw [←lev]
    exact (W.boundedFor ⟨_,hA⟩ hj).2.1
  let T := levels A c ∪ blockImage f
  have sub : T ⊆ levels A d := by
    intro y hy
    rcases ZFSet.mem_union.mp hy with old|p
    · exact observed.monotone _ (max_lt_iff.mp le).2.le old
    · obtain ⟨i,rfl⟩ := (blockImage_iff _ _).mp p
      exact (observed.toZFSet_mem_iff _).mpr ((q i).trans (max_lt_iff.mp le).1)
  have cover (z) : z ∈ T ↔ ∃ i, (letterValue h hc hf i).val = z := by
    rw [ZFSet.mem_union,blockImage_iff]
    constructor
    · rintro (hz|⟨j,rfl⟩)
      · exact ⟨.inl ⟨_,hz⟩,rfl⟩
      · exact ⟨.inr j,rfl⟩
    · rintro ⟨y,rfl⟩
      cases y with
      | inl x => exact .inl x.prop
      | inr j => exact .inr ⟨j,rfl⟩
  rw [generated_eq h pt F _ sub cover]
  exact W.definableHull_mem hA (stage _ hd) (W.join (stage _ (h.lt hc)) hr)

/-- For an arbitrary set predicate only its trace on the interpreted
domain matters. The companion elementary cut bounds that entire trace. -/
theorem Certificate.trace_mem (p : Certificate M θ x s) :
    x ∩ levels x θ ∈ levels x θ := by
  let V := relativeWorld p.height p.good
  have hc := p.good.lt p.reps.1
  have e := (p.good.2.2 p.c p.reps.1).1
  have ord (b : Ordinal.{u}) : b.toZFSet ∈ levels p.B p.c ↔ b < p.c :=
    observed.toZFSet_mem_iff _
  have tr := observed.transitive p.B p.c
  have eq : x ∩ levels x θ = x ∩ levels x p.c := by
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_inter,ZFSet.mem_inter]
    refine and_congr_right fun hy => ?_
    exact V.lower_classFor_trace ord tr e ⟨_,tr.mem_trans hy p.early⟩ ⟨_,p.early⟩
  rw [eq]
  exact observed.monotone x (p.height.lim.add_one_lt hc).le (observed.predicate_mem_succ _ _)

/-- No change of any stage or first-order structure below the height. -/
theorem restricted_levels (ha : a ≤ θ) : levels (x ∩ levels x θ) a = levels x a := by
  induction a using Ordinal.limitRecOn with
  | zero => rw [observed.zero,observed.zero]
  | add_one a ih =>
    have h := (Order.lt_succ a).le.trans ha
    apply ZFSet.ext
    intro y
    rw [observed.succ,observed.succ,ih h,definableOver_restrict (observed.monotone x h)]
  | limit a lim ih =>
    rw [observed.limit _ a lim,observed.limit _ a lim]
    exact congrArg ZFSet.iUnion (funext fun b : Set.Iio a => ih b.val b.prop (b.prop.le.trans ha))

theorem Certificate.selectors (p : Certificate M θ x s) :
    Nonempty (Selectors x (levels x θ)) := by
  let T := x ∩ levels x θ
  have eq (d) (hd : d ≤ θ) : levels T d = levels x d := restricted_levels hd
  have st (d) (hd : d ≤ θ) :
      structureOn T (levels x d) = structureOn x (levels x d) :=
    structureOn_congr fun _ h => ZFSet.mem_inter.trans
      (and_iff_left (observed.monotone x hd h))
  have h : Points θ T p.C := by
    refine ⟨p.decoded.1,p.decoded.2.1,fun d hd => ?_⟩
    have le := (p.decoded.lt hd).le
    rw [eq d le,eq θ le_rfl]
    unfold Elementary Invariant
    rw [st d le,st θ le_rfl]
    exact p.decoded.2.2 _ hd
  have mem : T ∈ levels T θ := (eq θ le_rfl).symm ▸ p.trace_mem
  have o : DefinableOrder T (levels T θ) := (relativeWorld p.height h).definableOrder rfl mem
  rw [eq θ le_rfl] at o
  unfold DefinableOrder at o
  rw [st θ le_rfl] at o
  exact Selectors.exists_of_order o ⟨_,(relativeWorld p.height p.decoded).empty⟩

namespace Block
variable {p : Certificate M θ x s} (u : Block p δ)

theorem internal_ranges (cov : Ambient.Covered M θ) (hx : x ∈ M) :
    generated u.letters ∈ M ∧ generated u.coded ∈ M := by
  obtain ⟨V,up,h,hr,e,l⟩ := cov hx u.image
  obtain ⟨F⟩ := p.selectors
  refine ⟨up (generated_mem p.decoded p.reps.1 F u.points u.bound V e l h hr),?_⟩
  obtain ⟨V,up,hB,hr,e,l⟩ := cov p.code u.image
  obtain ⟨F⟩ := (relativeWorld p.height p.good).selectors rfl (predicate_mem p.height p.small p.sub)
  exact up (generated_mem p.good p.reps.1 F u.points u.bound V e l hB hr)

theorem elementary : Elementary x (generated u.letters) x (levels x θ) := by
  obtain ⟨F⟩ := p.selectors
  exact generated_elementary F _

theorem initial_decoded {i j : Ordinal.{u}} (h : i ≤ j) :
    Elementary x (initialRange u.letters i) x (initialRange u.letters j) := by
  obtain ⟨F⟩ := p.selectors
  exact prefix_elementary F _ h

end Block

end IU.CardinalFoundation.Survival
