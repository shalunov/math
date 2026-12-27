import IUActualSurvivalRange
import IUActualSurvivalOrderType

/-!
# Internal direct systems of term ranges

The connecting embeddings are inclusions. A single graph in the same
universe records every object up to and including the final one. It is
obtained by Replacement using satisfaction on one bounded elementary
structure. No element of this system is an ambient truth predicate.
-/
noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}

variable {δ : Ordinal.{u}}

namespace Inner
attribute [local instance] structureOnX

def support (L E F d : ZFSet.{u}) :=
  ZFSet.sep (fun y => y ∈ L ∨ ∃ j ∈ d, ZFSet.pair j y ∈ F) E

theorem DP.support {I : Type} {L F d y : Fn.{u} I}
    (hl : DF L) (hf : DF F) (hd : DF d) (hy : DF y) :
    DP (I := I) (fun W v => y W v ∈ L W v ∨ ∃ j ∈ d W v, ZFSet.pair j (y W v) ∈ F W v) := by
  have j := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  apply ((hy.mem hl).or ((j.mem hd.up).and ((j.pair hy.up).mem hf.up)).ex).congr
  intro W v
  exact or_congr_right
    ⟨fun ⟨k,h⟩ => ⟨k.val,h⟩,fun ⟨k,h,s⟩ => ⟨⟨_,W.tr.mem_trans h (hd.1 W v)⟩,h,s⟩⟩

theorem World.support_mem (W : World.{u}) {L E F d : ZFSet.{u}}
    (hl : L ∈ W.X) (he : E ∈ W.X) (hf : F ∈ W.X) (hd : d ∈ W.X) :
    support L E F d ∈ W.X := by
  have q (i : Fin 4) := DF.var.{u} i
  obtain ⟨φ,r⟩ := DP.support (q 1) (q 2) (q 3) (q 0)
  let p : Fin 3 → ↥W.X := ![⟨_,hl⟩,⟨_,hf⟩,⟨_,hd⟩]
  obtain ⟨s,h⟩ := W.separation ⟨_,he⟩ p φ
  have eq (z : W.X) : z.val ∈ s.val ↔ z.val ∈ support L E F d :=
    (h z).trans ((and_congr_right fun _ => r W (Fin.cons z p)).trans (by rw [support,ZFSet.mem_sep];rfl))
  suffices s.val = support L E F d from this ▸ s.prop
  exact ZFSet.ext fun _ =>
    ⟨fun t => (eq ⟨_,W.tr.mem_trans t s.prop⟩).mp t,
      fun t => (eq ⟨_,W.tr.mem_trans (ZFSet.mem_sep.mp t).1 he⟩).mpr t⟩

theorem DF.hull {I : Type} {L E A F d : Fn.{u} I}
    (ha : DF A) (hl : DF L) (he : DF E) (hf : DF F) (hd : DF d) :
    DF (I := I) (fun W v => definableHull (A W v) (E W v)
      (support (L W v) (E W v) (F W v) (d W v))) := by
  have y := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have h : DF (I := I) (fun W v => support (L W v) (E W v) (F W v) (d W v)) :=
    DF.ext (fun W v => W.support_mem (hl.1 W v) (he.1 W v) (hf.1 W v) (hd.1 W v))
      (((y.mem he.up).and (DP.support hl.up hf.up hd.up y)).congr fun _ _ => by rw [support,ZFSet.mem_sep])
  apply DF.ext (fun W v => W.definableHull_mem (ha.1 W v) (he.1 W v) (h.1 W v))
  apply ((y.mem he.up).and (DP.singles ha.up he.up h.up y)).congr
  intro W v
  exact (and_congr_right fun _ => W.singles_iff ⟨_,ha.up.1 W v⟩ ⟨_,he.up.1 W v⟩ _ _).trans
    ZFSet.mem_sep.symm

theorem World.system_mem (W : World.{u}) {A L E F D : ZFSet.{u}}
    (ha : A ∈ W.X) (hl : L ∈ W.X) (he : E ∈ W.X) (hf : F ∈ W.X) (hd : D ∈ W.X) :
    ZFSet.range (fun i : D =>
      ZFSet.pair i.val (definableHull A E (support L E F i.val))) ∈ W.X := by
  have v (i : Fin 6) := DF.var.{u} i
  have q := (v 1).pair (DF.hull (v 2) (v 3) (v 4) (v 5) (v 1))
  exact W.image hd (fun i => ZFSet.pair i (definableHull A E (support L E F i)))
    (fun _ hi => W.pair hi (W.definableHull_mem ha he (W.support_mem hl he hf hi)))
    ((v 0).eq q) (n := 4) ![⟨_,ha⟩,⟨_,hl⟩,⟨_,he⟩,⟨_,hf⟩] (fun _ _ => Iff.rfl)

end Inner

def system {A : ZFSet.{u}} (ρ : Letter A c (Set.Iio δ) → ↥(levels A θ)) :=
  ZFSet.range (fun j : (δ+1).toZFSet => ZFSet.pair j.val (initialRange ρ j.val.rank))

theorem system_iff {A : ZFSet.{u}} (ρ : Letter A c (Set.Iio δ) → ↥(levels A θ))
    (z : ZFSet.{u}) :
    z ∈ system ρ ↔ ∃ d ≤ δ, z = ZFSet.pair d.toZFSet (initialRange ρ d) := by
  rw [system,ZFSet.mem_range]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨d,h,e⟩ := Ordinal.mem_toZFSet_iff.mp j.prop
    exact ⟨d,Order.lt_succ_iff.mp h,by rw [← e,Ordinal.rank_toZFSet]⟩
  · rintro ⟨d,h,rfl⟩
    exact ⟨⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ_iff.mpr h)⟩,by
      dsimp; rw [Ordinal.rank_toZFSet]⟩

theorem system_mem {A : ZFSet.{u}} (h : Points θ A C) (hc : C c.toZFSet)
    (F : Selectors A (levels A θ)) {f : Set.Iio δ → Ordinal.{u}}
    (pts : ∀ i, C (f i).toZFSet) (bound : ∃ t < θ, ∀ i, f i < t)
    (cov : Ambient.Covered M θ) (hA : A ∈ M) (hg : blockGraph f ∈ M)
    (hδ : δ < θ) : system (letterValue h hc pts) ∈ M := by
  obtain ⟨V,up,ha,hf,e,l⟩ := cov hA hg
  have stage (j : Ordinal.{u}) (hj : j < θ) : levels A j ∈ V.X := by
    rw [←e] at hj
    rw [←l]
    exact (V.boundedFor ⟨_,ha⟩ hj).2.1
  obtain ⟨t,ht,q⟩ := bound
  obtain ⟨d,hd,le,pt⟩ := h.2.1 _ (max_lt ht (h.lt hc))
  have old := observed.monotone A (max_lt_iff.mp le).2.le
  have gen (i) := (observed.toZFSet_mem_iff A).mpr ((q i).trans (max_lt_iff.mp le).1)
  have hd' : (δ+1).toZFSet ∈ V.X := V.index_mem (V.lim.add_one_lt (hδ.trans_eq e.symm))
  have g := V.system_mem ha (stage c (h.lt hc)) (stage d hd) hf hd'
  suffices eq : system (letterValue h hc pts) =
      ZFSet.range (fun j : (δ+1).toZFSet => ZFSet.pair j.val
        (definableHull A (levels A d) (support (levels A c) (levels A d) (blockGraph f) j.val)))
      from up (eq.symm ▸ g)
  · unfold system
    apply congrArg ZFSet.range
    funext j
    apply congrArg (ZFSet.pair j.val)
    obtain ⟨k,_,eq⟩ := Ordinal.mem_toZFSet_iff.mp j.prop
    rw [←eq,Ordinal.rank_toZFSet]
    let ρ := letterValue h hc pts ∘ Sum.map id
      (Subtype.val : {i : Set.Iio δ // i.val < k} → Set.Iio δ)
    let S := support (levels A c) (levels A d) (blockGraph f) k.toZFSet
    refine generated_eq h pt F ρ (S := S) ZFSet.sep_subset ?_
    intro z
    unfold S support
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨_,hz|⟨j,hj,hp⟩⟩
      · exact ⟨.inl ⟨_,hz⟩,rfl⟩
      · obtain ⟨i,rfl,rfl⟩ := (blockGraph_iff f j z).mp hp
        exact ⟨.inr ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mp hj⟩,rfl⟩
    · rintro ⟨x,rfl⟩
      cases x with
      | inl y => exact ⟨old y.prop,.inl y.prop⟩
      | inr i => exact ⟨gen i.val,.inr ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr i.prop,
          (blockGraph_iff f _ _).mpr ⟨i.val,rfl,rfl⟩⟩⟩

theorem Ambient.Covered.order {D E : ZFSet.{u}} (cov : Ambient.Covered M θ)
    (hd : D ∈ M) (he : E ∈ M) (wo : InternalWellOrder M D E) :
    WellFounded (fun i j : D => ZFSet.pair i.val j.val ∈ E) ∧
    ∃ α < θ, ∃ f : ↥D ≃ α.ToType,
      (∀ i j : D, ZFSet.pair i.val j.val ∈ E ↔ f i < f j) ∧
      ∃ F ∈ M, ZFSet.IsFunc D α.toZFSet F ∧
        ∀ i : D, ∀ z, ZFSet.pair i.val z ∈ F ↔ (f i : Ordinal).toZFSet = z := by
  obtain ⟨V,up,hD,hE,eq,_⟩ := cov hd he
  have t : InternalWellOrder V.X D E :=
    ⟨wo.irrefl,wo.trans,wo.total,fun T hT => wo.least T (up hT)⟩
  obtain ⟨α,hα,f,ord,F,hF,g,q⟩ := V.orderType hD hE t
  exact ⟨V.order_wf hD hE t,α,hα.trans_eq eq,f,ord,F,up hF,g,q⟩

/-- With the order type fixed, the same diagram simultaneously realizes
its membership quotient and the elementary system of all its prefixes. -/
def Direct (M : ZFSet.{u}) (A : ZFSet.{u}) (θ c b : Ordinal.{u}) (R D : ZFSet.{u})
    (ρ : Letter A c (Set.Iio δ) → ↥(levels A θ)) : Prop :=
  Realized b R D ρ ∧ generated ρ ∈ M ∧ system ρ ∈ M ∧
  (∀ z, z ∈ system ρ ↔ ∃ d ≤ δ, z = ZFSet.pair d.toZFSet (initialRange ρ d)) ∧
  Elementary A (generated ρ) A (levels A θ) ∧
  (∀ i j, i ≤ j → Elementary A (initialRange ρ i) A (initialRange ρ j)) ∧
  (∀ i, Order.IsSuccLimit i → ∀ z, z ∈ initialRange ρ i ↔ ∃ j < i, z ∈ initialRange ρ j) ∧
  initialRange ρ δ = generated ρ

theorem Block.systems {p : Certificate M θ x s} (u : Block p δ)
    (cov : Ambient.Covered M θ) (hx : x ∈ M) (hd : δ < θ) :
    Direct M x θ p.c p.b p.R s u.letters ∧
    Direct M p.B θ p.c p.b p.R
      (Silver.DiagramSet p.B (levels p.B p.c) p.R (levels p.B p.b)) u.coded := by
  obtain ⟨F⟩ := p.selectors
  obtain ⟨H⟩ := (relativeWorld p.height p.good).selectors rfl (predicate_mem p.height p.small p.sub)
  have l := system_mem p.decoded p.reps.1 F u.points u.bound cov hx u.graph hd
  have r := system_mem p.good p.reps.1 H u.points u.bound cov p.code u.graph hd
  obtain ⟨a,b⟩ := u.internal_ranges cov hx
  exact ⟨⟨u.realizes.1,a,l,system_iff _,u.elementary,fun _ _ => u.initial_decoded,
    fun _ lim _ => prefix_limit _ lim,prefix_top _⟩,
    ⟨u.realizes.2,b,r,system_iff _,u.coded_elementary,fun _ _ => u.initial_elementary,
      fun _ lim _ => prefix_limit _ lim,prefix_top _⟩⟩

/-- The set of test codes decides all truth values, with no external
parameter other than the indices and fixed objects of a test. -/
theorem Certificate.complete (p : Certificate M θ x s) {n : ℕ}
    (w : Fin n → ↥(levels x θ)) (slots : ∀ j, (w j).val ∈ levels x p.c ∨ p.C (w j).val) :
    ∃ v : Fin n → ↥(levels x p.b), Silver.Fits (levels x p.c) p.R v ∧
      Silver.Align p.C (levels x p.c) (Subtype.val ∘ v) (Subtype.val ∘ w) ∧
      ∀ ψ : language.Formula (Fin n),
        (Silver.Code ψ v ∈ s ↔ @Formula.Realize language _ (structureOn x (levels x θ)) _ ψ w) ∧
        (Silver.Code ψ.not v ∈ s ↔ Silver.Code ψ v ∉ s) := by
  have t := p.decoded.diagram_complete p.reps w slots
  rw [←p.signed] at t
  exact t

/-- No external well-foundedness hypothesis. The index isomorphism,
the indiscernibles, and the direct systems have graphs in the same M. -/
theorem Certificate.arbitrary_order (p : Certificate M θ x s)
    (cov : Ambient.Covered M θ) (hx : x ∈ M)
    {D E : ZFSet.{u}} (hd : D ∈ M) (he : E ∈ M) (wo : InternalWellOrder M D E) :
    WellFounded (fun i j : D => ZFSet.pair i.val j.val ∈ E) ∧
    ∃ α < θ, ∃ f : ↥D ≃ α.ToType,
      (∀ i j : D, ZFSet.pair i.val j.val ∈ E ↔ f i < f j) ∧
      (∃ F ∈ M, ZFSet.IsFunc D α.toZFSet F ∧
        ∀ i : D, ∀ z, ZFSet.pair i.val z ∈ F ↔ (f i : Ordinal).toZFSet = z) ∧
      ∃ u : Block p α,
        Direct M x θ p.c p.b p.R s u.letters ∧
        Direct M p.B θ p.c p.b p.R
          (Silver.DiagramSet p.B (levels p.B p.c) p.R (levels p.B p.b)) u.coded ∧
        (∀ i, initialRange u.letters i.val ⊆ levels x (u.index i) ∧
          initialRange u.coded i.val ⊆ levels p.B (u.index i)) ∧
        (∀ (i : Set.Iio α) (t : Expression x θ p.c (Set.Iio α)), Before i.val t → (t.eval u.letters).val.IsOrdinal →
          (t.eval u.letters).val ∈ (u.index i).toZFSet) ∧
        (∀ i (t : Expression x θ p.c (Set.Iio α)) (w : Fin t.arity → ↥(levels x θ)),
          Silver.Align p.C (levels x (u.index i)) (Subtype.val ∘ (u.letters ∘ t.slots))
            (Subtype.val ∘ w) →
          (t.eval u.letters).val ∈ (u.index i).toZFSet → t.eval u.letters = t.fn w) ∧
        (∀ j < p.c, ∀ d, j.toZFSet ∈ initialRange u.letters d ∧
          j.toZFSet ∈ initialRange u.coded d) ∧
        ∀ d, x ∈ initialRange u.coded d := by
  obtain ⟨wf,α,hα,f,ord,h⟩ := cov.order hd he wo
  obtain ⟨u⟩ := p.block hα
  obtain ⟨l,r⟩ := u.systems cov hx hα
  exact ⟨wf,α,hα,f,ord,h,u,l,r,u.initial_bounds,u.ordinal_before,u.remarkable,
    fun _ hj => u.named hj,fun d => (u.fixed d).2.2⟩

end IU.CardinalFoundation.Survival
