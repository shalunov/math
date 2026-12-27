import IU891OppositeSource

/-! Checked forward direction and exact remaining alternatives for the
canonical construction in necessity. These alternatives are conclusions
of the proof, with witnesses on the given F, and are not eliminated here. -/
open IU16410 IU823FO IU881 Classical
open IU882 (Ultra Big big_congr)
open IU881.Freeze
noncomputable section
namespace IU891.Ordered
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {n i j k l : N M}
variable {p q x y B C E I a b R s t : M.obj} {W T : Word M} {w : Table M}
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000

def CategoryInRandom (W T : Word M) (F : M.obj) :=
  ∃ j, T.cat j ∧
    let k := catIndex W T F j
    M.mem k.v W.tags ∧ ∃ p, At W.w k p ∧
      let g := finalSection W.w W.n (IU882.Q M) (catOutput W T F j) (baseClass M) k p
      Maps M (vectors M (W.rows k)) (IU882.Q M) g ∧
      ∀ d, Fair M (fun z => read M g (vector M (W.rows k) (read M W.params k.v) z) ≠ d)

def RandomInCategory (W T : Word M) (F : M.obj) :=
  ∃ j t, T.site j t ∧
    let k := randIndex W T F j t
    W.cat k ∧
    (∀ B, M.sub B (degrees M) →
      (Fair M (fun z => M.mem (degree (join (T.par j t) z)) B) ↔
        Big M (wordLaw W.w k) (fun p => IU882.Comeager M (fun z =>
          M.mem (read M (randSection W T F j t p) (IU882.cls z)) B)))) ∧
    Big M (wordLaw W.w k) (fun p =>
      Maps M (IU882.Q M) (degrees M) (randSection W T F j t p) ∧
      ∀ d, IU882.Comeager M (fun z => read M (randSection W T F j t p) (IU882.cls z) ≠ d))

def NoComputedInput (W T : Word M) (F : M.obj) :=
  ∃ j t, T.site j t ∧
    let k := randIndex W T F j t
    M.mem k.v W.tags ∧
    (∀ B, M.sub B (degrees M) →
      (Fair M (fun z => M.mem (degree (join (T.par j t) z)) B) ↔
        Big M (wordLaw W.w k) (fun p => Fair M (fun z =>
          M.mem (read M (randSection W T F j t p)
            (vector M (W.rows k) (read M W.params k.v) z)) B)))) ∧
    Big M (wordLaw W.w k) (fun p =>
      Maps M (vectors M (W.rows k)) (degrees M) (randSection W T F j t p) ∧
      ∀ d, Fair M (fun z => read M (randSection W T F j t p)
        (vector M (W.rows k) (read M W.params k.v) z) ≠ d)) ∧
    ∀ s, M.mem s (W.rows k) → ¬ ComputesRow W T F j t s

def MissingSmallTest (W T : Word M) (F : M.obj) :=
  ∃ i j t, T.cat i ∧ T.site j t ∧ i < j ∧
    let k := catIndex W T F i
    let b := randIndex W T F j t
    let s := supplier W T F b (M.ordered j.v t)
    W.cat k ∧ b < k ∧ W.site b s.v ∧ TLe (W.par b s.v) (T.par j t) ∧
    Supplies M W.full (priorAndBlock W.w W.n b) s.v F (position T.w T.n j t) ∧
    Big M (wordLaw W.w k) (fun p =>
      let g := sectionAt W.w k (categoryShort W T F i) p
      Maps M (IU882.Q M) (IU882.Q M) g ∧
      ∀ d, IU882.Comeager M (fun z => read M g (IU882.cls z) ≠ d)) ∧
    ¬ ∃ L, NullOutputs (T.par j t) L ∧ PrefixDetection W b k s.v (categoryShort W T F i) L

theorem matching_or_witness (ad : AD M) {F : M.obj}
    (r : Realizes M W.outcomes W.full T.outcomes T.full F) :
    Matching W T (randomAssignment W T F) (categoryTable W T F) ∨
      CategoryInRandom W T F ∨ RandomInCategory W T F ∨
      NoComputedInput W T F ∨ MissingSmallTest W T F := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no
  have cats (j) (h : T.cat j) : W.cat (catIndex W T F j) :=
    (category_alternative r h).resolve_right fun e => no (.inl ⟨j,h,e⟩)
  have active (j t) (h : T.site j t) : ActiveSite W T F j t := by
    rcases random_alternative r h with tag|⟨c,g⟩
    · refine ⟨tag,Classical.byContradiction ?_⟩
      intro miss
      exact no (.inr (.inr (.inl ⟨j,t,h,tag,no_row_witness r h tag miss⟩)))
    · exact (no (.inr (.inl ⟨j,t,h,c,category_prefix_fresh r h c.2,g⟩))).elim
  refine ⟨fun j t h => picked_site ad r h (active _ _ h),
    fun _ _ _ _ h g => picked_distinct ad r h g (active _ _ h) (active _ _ g),?_,?_⟩
  · intro j h
    rw [category_eq r h]
    have e := category_bound r h
    exact ⟨e.1,e.2.1,cats j h⟩
  · intro j t i h g
    rw [which_eq r h,category_eq r g]
    have u := active j t h
    have c := cats i g
    refine ⟨random_before_category ad r h g u c,fun l => ?_⟩
    rcases split_lt (catIndex W T F i) (randIndex W T F j t) with v|(v|v)
    · exact v
    · exact (c.2 (v ▸ u.1)).elim
    · have a := supplier_property ad r (random_bound r h).2.2.1 u.1 h u.2
      have z := (category_bound r g).2.2
      have b := category_sections W.valid z (W.category _ c.1 c.2)
      exact (no (.inr (.inr (.inr ⟨i,j,t,g,h,l,c,v,a.1,a.2.1,a.2.2,b,
        no_opposite_test ad r g h l u v⟩)))).elim

/-- A failure of the printed equivalence would have to yield a
particular reduction with one of the four displayed witnesses. -/
theorem failure_witness (bad : ¬ OrderedMatching M) :
    AD M ∧ ∃ (W T : Word M) (F : M.obj),
      Realizes M W.outcomes W.full T.outcomes T.full F ∧
      ¬ (∃ R C, Matching W T R C) ∧
      (CategoryInRandom W T F ∨ RandomInCategory W T F ∨
        NoComputedInput W T F ∨ MissingSmallTest W T F) := by
  have ad := (not_imp.mp bad).1
  refine ⟨ad,Classical.byContradiction ?_⟩
  intro no
  apply bad
  intro _ W T
  refine ⟨?_,ordered_matching_sufficiency ad W T⟩
  rintro ⟨F,r⟩
  rcases matching_or_witness ad r with m|w
  · exact ⟨_,_,m⟩
  · exact Classical.byContradiction fun e => no ⟨W,T,F,r,e,w⟩

end IU891.Ordered
