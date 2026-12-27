import IUActualSurvivalValidator

/-!
# The pure membership ground and its actual extension

Ordinary Separation and functional Replacement on the transitive
carrier suffice. The internal power set need contain only the subsets
present in the model. No elementary model or indiscernibles are fields
of the ground. The ordinal height and its arithmetic are derived.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

open CutTemplate Inner
open scoped Ordinal

variable {M N x s B : ZFSet.{u}} {θ a b c γ : Ordinal.{u}} {C : ZFSet.{u} → Prop}

open Silver (membership memberStructure eraseAux eraseAux_iff)

def Holds {I : Type} (φ : membership.Formula I) (v : I → ↥M) :=
  @Formula.Realize membership M (memberStructure M) _ φ v

/-- A fragment of ordinary set theory, in the pure membership language.
The transitivity assumption is already part of InternalForcing. -/
structure SetUniverse (M : ZFSet.{u}) : Prop where
  base : GroundBase M
  infinite : (ω : Ordinal.{u}).toZFSet ∈ M
  power : ∀ d ∈ M, ∃ s ∈ M, ∀ z ∈ M, z ∈ s ↔ z ⊆ d
  separation : ∀ {I : Type} [Finite I] (φ : membership.Formula (I ⊕ Fin 1))
    (v : I → ↥M) (d : M), ∃ t : M, ∀ x : M,
      x.val ∈ t.val ↔ x.val ∈ d.val ∧ Holds φ (Sum.elim v fun _ => x)
  replacement : ∀ {I : Type} [Finite I] (φ : membership.Formula (I ⊕ Fin 2))
    (v : I → ↥M) (d : M),
    (∀ x : M, x.val ∈ d.val → ∃! y : M, Holds φ (Sum.elim v ![x,y])) →
    ∃ t : M, ∀ y : M,
      y.val ∈ t.val ↔ ∃ x : M, x.val ∈ d.val ∧ Holds φ (Sum.elim v ![x,y])

theorem SetUniverse.normal (Z : SetUniverse M) (tr : M.IsTransitive) :
    Ambient.Normal M tr := by
  let W : Arena.{u} := ⟨M,∅,tr,Z.base⟩
  refine ⟨Z.base,⟨?_,?_⟩,Z.power⟩
  · intro I fin R dp v d hd
    obtain ⟨φ,p⟩ := dp
    obtain ⟨t,spec⟩ := Z.separation (eraseAux φ) v ⟨d,hd⟩
    refine ⟨_,t.prop,fun x hx => (spec ⟨_,hx⟩).trans (and_congr_right fun _ => ?_)⟩
    exact (eraseAux_iff M φ _ default).trans (p W (Sum.elim v fun _ => ⟨x,hx⟩))
  · intro I fin R dp v d hd total
    obtain ⟨φ,p⟩ := dp
    have read (x y : M) : Holds (eraseAux φ) (Sum.elim v ![x,y]) ↔ R W v x.val y.val :=
      (eraseAux_iff M φ _ default).trans (p W (Sum.elim v ![x,y]))
    obtain ⟨t,spec⟩ := Z.replacement (eraseAux φ) v ⟨d,hd⟩ (by
      intro x hx
      obtain ⟨y,hy,ok,u⟩ := total x.val hx
      exact ⟨⟨_,hy⟩,(read x _).mpr ok,fun z hz => Subtype.ext (u _ z.prop ((read x z).mp hz))⟩)
    refine ⟨_,t.prop,fun y hy => (spec ⟨_,hy⟩).trans ?_⟩
    exact ⟨fun ⟨x,hx,h⟩ => ⟨_,hx,(read x _).mp h⟩,
      fun ⟨x,hx,h⟩ => ⟨⟨_,tr.mem_trans hx hd⟩,hx,(read _ _).mpr h⟩⟩

def ordinals (M : ZFSet.{u}) := ZFSet.sep ZFSet.IsOrdinal M

theorem ordinals_ordinal (tr : M.IsTransitive) : (ordinals M).IsOrdinal := by
  refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr ⟨?_,fun _ h => (ZFSet.mem_sep.mp h).2⟩
  intro x hx y hy
  obtain ⟨hm,ho⟩ := ZFSet.mem_sep.mp hx
  exact ZFSet.mem_sep.mpr ⟨tr.mem_trans hy hm,ho.mem hy⟩

theorem ordinals_iff (tr : M.IsTransitive) (i : Ordinal.{u}) :
    i.toZFSet ∈ M ↔ i < (ordinals M).rank := by
  rw [← Ordinal.toZFSet_mem_toZFSet_iff,(ordinals_ordinal tr).toZFSet_rank_eq,
    ordinals,ZFSet.mem_sep,and_iff_left (ZFSet.isOrdinal_toZFSet _)]

def SetUniverse.world (Z : SetUniverse M) (tr : M.IsTransitive) : Ambient.World.{u} :=
  ⟨M,(ordinals M).rank,tr,ordinals_iff tr,Z.infinite,Or.inr (Z.normal tr)⟩

theorem Blocks.add_closed (h : Blocks M θ C) (lim : Order.IsSuccLimit θ)
    (ha : a < θ) (hb : b < θ) : a+b < θ := by
  obtain ⟨f,s,_,_,t,ht,p⟩ := h a ha _ (lim.add_one_lt hb)
  have bound (i : Ordinal.{u}) (hi : i < b+1) : a+i ≤ f ⟨i,hi⟩ := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases z : i = 0
      · subst i
        rw [add_zero]
        exact (p _).1.le
      by_contra! bad
      obtain ⟨j,hj,e⟩ := (Ordinal.lt_add_iff z).mp bad
      exact (s (show (⟨j,hj.trans hi⟩ : Set.Iio (b+1)) < ⟨i,hi⟩ from hj)).not_ge
        (e.trans (ih j hj (hj.trans hi)))
  exact (bound b (Order.lt_succ b)).trans_lt ((p _).2.1.trans ht)

theorem Ambient.World.ground (W : Ambient.World.{u}) (h : EverySet W.X W.θ) : Ground W.X W.θ := by
  obtain ⟨_,p,_⟩ := h _ W.empty
  exact ⟨W.base,⟨W.lim,W.infinite,fun _ l _ r => p.blocks.add_closed W.lim l r⟩,W.ord⟩

def Ambient.World.genericExtension (W : Ambient.World.{u}) (h : EverySet W.X W.θ)
    (P : InternalForcing W.X) {G : Set P.Conditions} (hg : Generic P G) : Ambient.World.{u} :=
  ⟨extension P G,W.θ,fun _ hy _ hx => extension_transitive P G hy hx,
    same_ordinals P hg (W.ground h) h,all_old P hg (W.ground h) h.forget W.omega_mem,
    Or.inl (fun _ _ => extension_cover P hg (W.ground h) h)⟩

theorem Ambient.World.preserve_sentence (W : Ambient.World.{u})
    (h : Satisfies W.X) (P : InternalForcing W.X)
    {G : Set P.Conditions} (hg : Generic P G) : Satisfies (extension P G) := by
  have all := (sentence_iff W).mp h
  apply (sentence_iff (W.genericExtension all P hg)).mpr
  exact preserve P hg (W.ground all) all

end IU.CardinalFoundation.Survival
