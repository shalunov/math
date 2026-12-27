import IUActualIndiscernibleInternalTests

/-!
# The closed sequence of elementary cuts from the original indiscernible terms

Invariants and Universality, §13.B.4. Use the checked marked-predicate
transfer and the same term model, including at the external length κ.
Only the restrictions to small lengths are treated as objects of Vκ.
-/

namespace IU.CardinalFoundation.IndiscernibleClub
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Relative IndiscernibleTerms Mark Inside
open scoped Cardinal Ordinal
universe u
noncomputable section

section Normal
variable {a b : Ordinal.{u}} {L : Language.{u,u}} {P : Type u}
  {X : ZFSet.{u}} [L.Structure ↥X] (B : Bank L X P)

def pos (h : a < b) : b.ToType := Ordinal.ToType.mk ⟨a,h⟩

@[simp] theorem pos_val (h : a < b) : (pos h : Ordinal) = a := by
  simp only [pos, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]

theorem before (h : a < b) (i : a.ToType) : Bank.inc h.le i < pos h := by
  apply (@Ordinal.ToType.mk b).symm.lt_iff_lt.mp
  change (Bank.inc h.le i : Ordinal) < (pos h : Ordinal)
  rw [Bank.inc_toOrd,pos_val]
  exact i.toOrd.property

theorem before_iff (h : a < b) (j : b.ToType) :
    j < pos h ↔ ∃ i : a.ToType, Bank.inc h.le i = j := by
  constructor
  · intro hj
    have lt : (j : Ordinal) < a := by
      rw [← pos_val h]
      exact (@Ordinal.ToType.mk b).symm.strictMono hj
    refine ⟨pos lt, (@Ordinal.ToType.mk b).symm.injective (Subtype.ext ?_)⟩
    change (Bank.inc h.le (pos lt) : Ordinal) = (j : Ordinal)
    rw [Bank.inc_toOrd,pos_val]
  · rintro ⟨i,rfl⟩
    exact before h i

/-- A finite order pattern around a limit position can be moved entirely
below it while keeping all of its earlier coordinates. -/
theorem lower_pattern (ha : Order.IsSuccLimit a) (h : a < b) (S : Finset b.ToType) :
    ∃ d : b.ToType → b.ToType, StrictMonoOn d ↑S ∧
      (∀ j ∈ S, j < pos h → d j = j) ∧ d (pos h) < pos h := by
  classical
  let e := Bank.inc h.le
  let r₀ := Function.extend e id (fun _ => pos ha.pos)
  obtain ⟨i,hi⟩ := Bank.finite_upper_bound ha (S.image r₀)
  obtain ⟨r,hr,fix,-⟩ := Bank.finite_compression ha h.le i S
  refine ⟨e ∘ r,fun _ hj _ hk hjk => e.strictMono (hr hj hk hjk),?_,before h _⟩
  intro j hj lt
  obtain ⟨u,rfl⟩ := (before_iff h j).mp lt
  have hb : r₀ (e u) = u := e.injective.extend_apply _ _ _
  have hu : u ∈ S.image r₀ := hb ▸ Finset.mem_image_of_mem r₀ hj
  exact fix _ hj (e.strictMono (hi u hu))

variable (hi : ∀ i j, i < j → (B.point i).val ∈ (B.point j).val)
  (tail : B.TailEquality)

include hi tail in
/-- No gap at a limit generator. Realize both placements on the union
of two finite supports. The low read is transferred to the lower cut
before the remarkability law is used to move the block back up. -/
theorem below_limit (ha : Order.IsSuccLimit a) (h : a < b)
    (q : B.Model b) (hq : B.Mem b q (B.generator (pos h))) :
    ∃ i : a.ToType, B.Mem b q (B.generator (Bank.inc h.le i)) := by
  revert hq
  refine Quotient.inductionOn q ?_
  intro t ht
  let k := pos h
  let w : Terms L P b := .var (.inl k)
  let S := t.varFinsetLeft ∪ w.varFinsetLeft
  have st : t.varFinsetLeft ⊆ S := Finset.subset_union_left
  have sk : k ∈ S := Finset.mem_union_right _ (by simp [w])
  obtain ⟨d,hd,he,dk⟩ := lower_pattern ha h S
  let D := S ∪ S.image d
  let f : b.ToType → Index.{u} := place _ D.countable_toSet
  have hD : StrictMonoOn f ↑D := place_strict _ _
  have hf : StrictMonoOn f ↑S :=
    fun _ hj _ hl lt => hD (Finset.mem_union_left _ hj) (Finset.mem_union_left _ hl) lt
  have hg : StrictMonoOn (f ∘ d) ↑S :=
    fun _ hj _ hl lt => hD (Finset.mem_union_right _ (Finset.mem_image_of_mem d hj))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem d hl)) (hd hj hl lt)
  have lt : f (d k) < f k := hD (Finset.mem_union_right _ (Finset.mem_image_of_mem d sk))
    (Finset.mem_union_left _ sk) dk
  have low : (B.eval (f ∘ d) t).val ∈ (B.point (f (d k))).val :=
    (B.independent t w (Bank.pairPlacement t w) _ (place_strict _ _) hg).2.mp ht
  have eq := Bank.remarkable hi tail t k (f (d k)) (f ∘ d) f
    (fun _ hx _ hy l => hg (st hx) (st hy) l) (fun _ hx _ hy l => hf (st hx) (st hy) l)
    (fun j hj l => ⟨congrArg f (he j (st hj) l),hg (st hj) sk l⟩)
    (fun j hj l => ⟨hg.monotoneOn sk (st hj) l, lt.le.trans (hf.monotoneOn sk (st hj) l)⟩)
    low
  rw [eq] at low
  obtain ⟨i,ei⟩ := (before_iff h _).mp dk
  refine ⟨i,?_⟩
  rw [ei]
  let u : Terms L P b := .var (.inl (d k))
  have sub : t.varFinsetLeft ∪ u.varFinsetLeft ⊆ D := by
    rw [show u.varFinsetLeft = {d k} by simp [u] ]
    exact Finset.union_subset (st.trans Finset.subset_union_left)
      (Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem d sk)))
  exact (B.independent t u (Bank.pairPlacement t u) f (place_strict _ _)
    (fun _ hx _ hy l => hD (sub hx) (sub hy) l)).2.mpr low

end Normal

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {A : ZFSet.{u}}
  {κ : Cardinal.{u}} {γ a b : Ordinal.{u}} {L : Language.{u,u}}
  [L.Structure ↥(level A κ.ord)]
  {E : SourceExpansion L (level A κ.ord) A level}
  (B : Bank L (level A κ.ord) (γ+1).ToType) {U : B.Unary A}
  (laws : HullConclusions E B U) (H : LevelObservation level) (hκ : κ.IsInaccessible)

include laws in
theorem generator_fixed (hl : Order.IsSuccLimit a) (h : a ≤ b) (i : a.ToType) :
    B.collapse (B.generator (Bank.inc h i)) = B.collapse (B.generator i) := by
  have eq := laws.2.2.2.2.2.2.2.1 a b hl h (B.collapseIso E.sep_ok a (B.generator i))
  rw [B.hullMap_collapseIso, B.modelMap_generator] at eq
  exact eq

/- Here the quotient has length κ externally. The factorization of
each term through one smaller limit identifies its actual collapse. -/
include laws hκ in
theorem full_hull : B.hull κ.ord = level A κ.ord := by
  have lim := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  have union := laws.2.2.2.2.2.2.2.2.2.1
  have fix := laws.2.2.2.2.2.2.2.1
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    let y : B.hull κ.ord := ⟨x,hx⟩
    obtain ⟨a,ha,p,hp⟩ := B.hullMap_cover E.sep_ok lim y
    obtain ⟨b,hb,hl,hab⟩ := LevelObservation.later_limit hκ ha
    have he : B.hullMap E.sep_ok (Bank.inc hb.le)
        (B.hullMap E.sep_ok (Bank.inc hab.le) p) = y := by
      rw [← B.hullMap_trans, ← Bank.inc_trans]
      exact hp
    have hfix := fix b κ.ord hl hb.le (B.hullMap E.sep_ok (Bank.inc hab.le) p)
    rw [he] at hfix
    change y.val ∈ level A κ.ord
    rw [hfix]
    exact (laws.2.2.2.2.1 b hb).2.2.2.1 (B.hullMap E.sep_ok (Bank.inc hab.le) p).property
  · intro hx
    rw [← union] at hx
    obtain ⟨i,hi⟩ := ZFSet.mem_iUnion.mp hx
    let y : B.hull i.val.val := ⟨x,hi⟩
    have m := (B.hullMap E.sep_ok (Bank.inc i.val.property.le) y).property
    rw [fix _ _ i.property i.val.property.le y] at m
    exact m

def point (i : κ.ord.ToType) : B.hull κ.ord := B.atHull (.var (.inl i))

def heightAt (i : κ.ord.ToType) : Ordinal.{u} := (point B i).val.rank

include laws in
theorem point_ord (i : κ.ord.ToType) : (point B i).val.IsOrdinal :=
  B.collapse_generator_isOrdinal laws.1.ord i

include laws in
theorem point_eq (i : κ.ord.ToType) : (heightAt B i).toZFSet = (point B i).val :=
  (point_ord B laws i).toZFSet_rank_eq

include laws in
theorem height_strict : StrictMono (heightAt B) :=
  fun _ _ hij => ZFSet.rank_lt_of_mem (B.collapse_generator_mem laws.1.increasing hij)

include laws H hκ in
theorem height_lt (i : κ.ord.ToType) : heightAt B i < κ.ord := by
  have h := ZFSet.rank_lt_of_mem (point B i).property
  exact h.trans_eq ((congrArg ZFSet.rank (full_hull B laws hκ)).trans (H.rank_eq A _))

include laws in
theorem height_ge (i : κ.ord.ToType) : (i : Ordinal) ≤ heightAt B i := by
  have h := B.le_generator_rank laws.1.increasing (i : Ordinal) i.toOrd.property
  have e : pos (show (i : Ordinal) < κ.ord from i.toOrd.property) = i := OrderIso.apply_symm_apply _ _
  change (i : Ordinal) ≤ heightAt B (pos _) at h
  rwa [e] at h

include laws in
/-- The collapsed ordinal at each limit position is the supremum of
the earlier collapsed ordinals. This argument uses no closure of the
original ω₁-sized set of points. -/
theorem continuous (hl : Order.IsSuccLimit a) (ha : a < κ.ord) {δ : Ordinal.{u}} :
    δ < heightAt B (pos ha) ↔ ∃ i : a.ToType, δ < heightAt B (Bank.inc ha.le i) := by
  constructor
  · intro h
    have hm := Ordinal.toZFSet_mem_toZFSet_iff.mpr h
    rw [point_eq B laws] at hm
    obtain ⟨q,hq,hδ⟩ := (B.mem_collapse _ (B.generator (pos ha))).mp hm
    obtain ⟨i,hi⟩ := below_limit B laws.1.increasing laws.1.tail hl ha q hq
    refine ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mp ?_⟩
    rw [point_eq B laws,← hδ]
    exact (B.collapse_mem_iff E.sep_ok _ _).mpr hi
  · rintro ⟨i,hi⟩
    exact hi.trans (height_strict B laws (before ha i))

include laws H in
/-- The elementary substructure at the indicated limit length ends
exactly at the next generator of the full-length model. -/
theorem cut_eq (hl : Order.IsSuccLimit a) (ha : a < κ.ord) :
    B.hull a = level A (heightAt B (pos ha)) := by
  have e := laws.2.2.2.1 a
  refine e.trans (congrArg (level A) ?_)
  apply le_antisymm
  · refine le_of_forall_lt fun δ hδ => ?_
    have hm : δ.toZFSet ∈ B.hull a := by rw [e]; exact (H.toZFSet_mem_iff _).mpr hδ
    obtain ⟨q,eq⟩ := ZFSet.mem_range.mp hm
    have ho : (B.collapse q).IsOrdinal := eq.symm ▸ ZFSet.isOrdinal_toZFSet δ
    obtain ⟨i,hi⟩ := Bank.ordinal_below_generator laws.1.increasing laws.1.ord H laws.1.cuts
      U E.sep_ok E.witness (H.transitive A _) hl q ho
    apply (continuous B laws hl ha).mpr
    refine ⟨i,Ordinal.toZFSet_mem_toZFSet_iff.mp ?_⟩
    rw [point_eq B laws,← eq]
    change B.collapse q ∈ B.collapse (B.generator (Bank.inc ha.le i))
    rw [generator_fixed B laws hl]
    exact (B.collapse_mem_iff E.sep_ok _ _).mpr hi
  · refine le_of_forall_lt fun δ hδ => ?_
    obtain ⟨i,hi⟩ := (continuous B laws hl ha).mp hδ
    have hm := Ordinal.toZFSet_mem_toZFSet_iff.mpr hi
    rw [point_eq B laws] at hm
    change δ.toZFSet ∈ B.collapse (B.generator (Bank.inc ha.le i)) at hm
    rw [generator_fixed B laws hl] at hm
    have hy := (B.hull_transitive a).mem_trans hm (ZFSet.mem_range_self (B.generator i))
    rw [e] at hy
    exact (H.toZFSet_mem_iff _).mp hy

include laws H in
theorem cut_elementary (hl : Order.IsSuccLimit a) (ha : a < κ.ord) :
    Elementary A (level A (heightAt B (pos ha))) A (level A κ.ord) := by
  rw [← cut_eq B laws H hl ha]
  exact laws.2.2.2.2.2.2.2.2.1 ⟨⟨a,ha⟩,hl⟩

/-- Closure at every limit point below κ and unboundedness in κ.
The class is external. Each of its bounded restrictions can be represented
in the von Neumann stage. -/
def Club (κ : Cardinal.{u}) (C : Set Ordinal.{u}) : Prop :=
  (∀ i ∈ C, i < κ.ord) ∧ (∀ i < κ.ord, ∃ j ∈ C, i < j) ∧
    ∀ d < κ.ord, Order.IsSuccLimit d →
      (∀ i < d, ∃ j ∈ C, i < j ∧ j < d) → d ∈ C

theorem bounded_part (C : Set Ordinal.{u}) (ha : a < κ.ord) :
    ∃ S ∈ V κ, ∀ i : Ordinal.{u}, i.toZFSet ∈ S ↔ i < a ∧ i ∈ C := by
  let S := ZFSet.sep (fun z => z.rank ∈ C) a.toZFSet
  refine ⟨S,ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (ord_mem ha),fun i => ?_⟩
  unfold S
  rw [ZFSet.mem_sep,Ordinal.rank_toZFSet,Ordinal.toZFSet_mem_toZFSet_iff]

/- A countable increasing iteration stays strictly below the inaccessible. -/
include hκ in
theorem iteration (f : κ.ord.ToType → κ.ord.ToType) (hf : ∀ i, i < f i) (ha : a < κ.ord) :
    ∃ d < κ.ord, a < d ∧ Order.IsSuccLimit d ∧
      ∀ i < d, ∃ j : κ.ord.ToType, i < (j : Ordinal) ∧ (f j : Ordinal) < d := by
  let t (n : ℕ) := f^[n] (pos ha)
  let s (n : ULift.{u} ℕ) := (t n.down : Ordinal)
  let d := ⨆ n, s n
  have small : d < κ.ord := by
    refine Ordinal.iSup_lt_of_lt_cof (f := s) ?_ (fun n => (t n.down).toOrd.property)
    rw [Cardinal.mk_uLift,Cardinal.mk_nat,Cardinal.lift_aleph0]
    exact hκ.aleph0_lt.trans_le hκ.le_cof_ord
  have step (n : ℕ) : t (n+1) = f (t n) := Function.iterate_succ_apply' _ _ _
  have lt (n : ℕ) : (t n : Ordinal) < d := by
    apply lt_of_lt_of_le _ (Ordinal.le_iSup s ⟨n+1⟩)
    change (t n : Ordinal) < (t (n+1) : Ordinal)
    rw [step]
    exact (@Ordinal.ToType.mk κ.ord).symm.strictMono (hf _)
  have ad : a < d := by
    have z := lt 0
    change (pos ha : Ordinal) < d at z
    rwa [pos_val] at z
  have mid (i) (h : i < d) : ∃ j : κ.ord.ToType, i < (j : Ordinal) ∧ (f j : Ordinal) < d := by
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp h
    exact ⟨t n.down,hn,by rw [← step]; exact lt _⟩
  refine ⟨d,small,ad,?_,mid⟩
  apply Order.isSuccLimit_iff_of_orderBot.mpr
  refine ⟨(bot_le.trans_lt ad).ne', Order.isSuccPrelimit_iff_succ_lt.mpr ?_⟩
  intro i hi
  obtain ⟨j,ij,jd⟩ := mid i hi
  exact (Order.succ_le_of_lt ij).trans_lt
    (lt_trans (show (j : Ordinal) < (f j : Ordinal) from
      (@Ordinal.ToType.mk κ.ord).symm.strictMono (hf _)) jd)

variable {C D : Set Ordinal.{u}}

theorem Club.step (hc : Club κ C) :
    ∃ f : κ.ord.ToType → κ.ord.ToType, ∀ i, i < f i ∧ (f i : Ordinal) ∈ C := by
  choose f h using fun i : κ.ord.ToType => hc.2.1 (i : Ordinal) i.toOrd.property
  let g (i) := pos (hc.1 (f i) (h i).1)
  refine ⟨g,fun i => ?_⟩
  have he : (g i : Ordinal) = f i := pos_val _
  refine ⟨(@Ordinal.ToType.mk κ.ord).symm.lt_iff_lt.mp ?_, he.symm ▸ (h i).1⟩
  change (i : Ordinal) < (g i : Ordinal)
  rw [he]
  exact (h i).2

theorem Club.inter (hκ : κ.IsInaccessible) (hc : Club κ C) (hd : Club κ D) :
    Club κ (C ∩ D) := by
  obtain ⟨f,hf⟩ := hc.step
  obtain ⟨g,hg⟩ := hd.step
  refine ⟨fun i h => hc.1 i h.1,?_,?_⟩
  · intro i hi
    obtain ⟨d,hd',lt,hl,mid⟩ := iteration hκ (g ∘ f)
      (fun j => (hf j).1.trans (hg _).1) hi
    refine ⟨d,⟨hc.2.2 d hd' hl ?_,hd.2.2 d hd' hl ?_⟩,lt⟩
    · intro j hj
      obtain ⟨k,lk,uk⟩ := mid j hj
      exact ⟨_,(hf k).2,lk.trans ((@Ordinal.ToType.mk κ.ord).symm.strictMono (hf k).1),
        lt_trans ((@Ordinal.ToType.mk κ.ord).symm.strictMono (hg (f k)).1) uk⟩
    · intro j hj
      obtain ⟨k,lk,uk⟩ := mid j hj
      exact ⟨_,(hg (f k)).2,lk.trans ((@Ordinal.ToType.mk κ.ord).symm.strictMono
        ((hf k).1.trans (hg _).1)),uk⟩
  · intro d h hl mid
    refine ⟨hc.2.2 d h hl ?_,hd.2.2 d h hl ?_⟩
    · intro i hi
      obtain ⟨j,hj,lt⟩ := mid i hi
      exact ⟨j,hj.1,lt⟩
    · intro i hi
      obtain ⟨j,hj,lt⟩ := mid i hi
      exact ⟨j,hj.2,lt⟩

/-- The elementary cuts whose ordinal position is the ordinal itself. -/
def fixedCuts : Set Ordinal.{u} :=
  {a | ∃ ha : a < κ.ord, Order.IsSuccLimit a ∧ heightAt B (pos ha) = a}

include laws in
theorem height_fixed (hl : Order.IsSuccLimit a) (ha : a < κ.ord)
    (h : ∀ i : κ.ord.ToType, (i : Ordinal) < a → heightAt B i < a) :
    heightAt B (pos ha) = a := by
  apply le_antisymm
  · refine le_of_forall_lt fun δ hδ => ?_
    obtain ⟨i,hi⟩ := (continuous B laws hl ha).mp hδ
    exact hi.trans (h _ (by rw [Bank.inc_toOrd]; exact i.toOrd.property))
  · simpa only [pos_val] using height_ge B laws (pos ha)

include laws H hκ in
theorem fixed_club : Club κ (fixedCuts B) := by
  refine ⟨fun _ h => by obtain ⟨ha,_⟩ := h; exact ha,?_,?_⟩
  · intro i hi
    let f (j : κ.ord.ToType) :=
      pos ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).succ_lt (height_lt B laws H hκ j))
    have ef (j) : (f j : Ordinal) = Order.succ (heightAt B j) := pos_val _
    have hf (j) : j < f j := by
      apply (@Ordinal.ToType.mk κ.ord).symm.lt_iff_lt.mp
      change (j : Ordinal) < (f j : Ordinal)
      rw [ef]
      exact (height_ge B laws j).trans_lt (Order.lt_succ _)
    obtain ⟨d,hd,lt,hl,mid⟩ := iteration hκ f hf hi
    refine ⟨d,⟨hd,hl,height_fixed B laws hl hd ?_⟩,lt⟩
    intro j hj
    obtain ⟨k,jk,kd⟩ := mid _ hj
    rw [ef] at kd
    exact ((height_strict B laws) ((@Ordinal.ToType.mk κ.ord).symm.lt_iff_lt.mp jk)).trans
      ((Order.lt_succ _).trans kd)
  · intro d hd hl mid
    refine ⟨hd,hl,height_fixed B laws hl hd ?_⟩
    intro j hj
    obtain ⟨k,⟨hk,-,eq⟩,jk,kd⟩ := mid _ hj
    refine lt_trans (height_strict B laws (show j < pos hk from ?_)) (eq.trans_lt kd)
    apply (@Ordinal.ToType.mk κ.ord).symm.lt_iff_lt.mp
    change (j : Ordinal) < (pos hk : Ordinal)
    rwa [pos_val]

include laws H in
theorem fixed_hull (ha : a ∈ fixedCuts B) : B.hull a = level A a := by
  obtain ⟨h,hl,eq⟩ := ha
  exact (cut_eq B laws H hl h).trans (congrArg (level A) eq)

include laws H in
theorem fixed_elementary (ha : a ∈ fixedCuts B) :
    Elementary A (level A a) A (level A κ.ord) := by
  obtain ⟨h,hl,eq⟩ := ha
  have he := cut_elementary B laws H hl h
  rwa [eq] at he

include laws H in
theorem fixed_early (ha : a ∈ fixedCuts B) : γ < a := by
  let β := pos (show γ < γ + 1 by exact lt_add_one γ)
  have eq : B.collapse (B.named a β) = γ.toZFSet := by
    apply B.collapse_named_le a id laws.1.names γ (lt_add_one _).le
    rw [laws.1.names]
    exact congrArg Ordinal.toZFSet (pos_val _)
  apply (H.toZFSet_mem_iff _).mp
  rw [← fixed_hull B laws H ha,← eq]
  exact ZFSet.mem_range_self _

section Relabel
variable {n m : ℕ}

include laws in
/-- A relabeling need only preserve the order on the actual joint
support. Neither placement uses an embedding of κ into ω₁. -/
theorem formula_relabel (φ : language.Formula (Fin m))
    (v : Fin m → Terms L (γ+1).ToType b) (d : b.ToType → b.ToType)
    (hd : ∀ i j, ∀ x ∈ (v i).varFinsetLeft, ∀ y ∈ (v j).varFinsetLeft,
      x < y → d x < d y) :
    @Formula.Realize language _ (structureOn A (B.hull b)) _ φ
      (fun i => B.atHull ((v i).relabel (Sum.map d id))) ↔
    @Formula.Realize language _ (structureOn A (B.hull b)) _ φ (B.atHull ∘ v) := by
  let r (i) := (v i).relabel (Sum.map d id)
  let S := Finset.univ.biUnion fun i => (v i).varFinsetLeft
  let T := (S.image d) ∪ Finset.univ.biUnion fun i => (r i).varFinsetLeft
  have sub (i) : (v i).varFinsetLeft ⊆ S :=
    Finset.subset_biUnion_of_mem (fun i => (v i).varFinsetLeft) (Finset.mem_univ i)
  have sub' (i) : (r i).varFinsetLeft ⊆ T := Finset.Subset.trans
    (Finset.subset_biUnion_of_mem (fun j => (r j).varFinsetLeft) (Finset.mem_univ i))
    Finset.subset_union_right
  let f : b.ToType → Index.{u} := place _ T.countable_toSet
  have hf : StrictMonoOn f ↑T := place_strict _ _
  have hg : StrictMonoOn (f ∘ d) ↑S := by
    intro x hx y hy lt
    apply hf (Finset.mem_union_left _ (Finset.mem_image_of_mem d hx))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem d hy))
    obtain ⟨i,-,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j,-,hj⟩ := Finset.mem_biUnion.mp hy
    exact hd i j x hi y hj lt
  have eq : B.eval f ∘ r = B.eval (f ∘ d) ∘ v := by
    funext i
    simp only [Function.comp_apply,r,Bank.eval,Term.realize_relabel,Sum.elim_comp_map]
    rfl
  have hf' := Bank.transfer_formula U E.sep_ok E.witness φ r sub' f hf
  have hg' := Bank.transfer_formula U E.sep_ok E.witness φ v sub (f ∘ d) hg
  rw [laws.2.1 b,eq] at hf'
  rw [laws.2.1 b] at hg'
  exact hf'.trans hg'.symm

theorem move_tail {α : Type u} [LinearOrder α] (k : α) (f g : Fin n → α)
    (hf : StrictMono f) (hg : StrictMono g) (ef : ∀ i, k ≤ f i) (eg : ∀ i, k ≤ g i) :
    ∃ d : α → α, (∀ j < k, d j = j) ∧ (∀ i, d (f i) = g i) ∧
      StrictMonoOn d {j | j < k ∨ j ∈ Set.range f} := by
  classical
  let d := Function.extend f g id
  have eq (j) (h : j < k) : d j = j := by
    have hn : ¬ ∃ i, f i = j := by
      rintro ⟨i,rfl⟩
      exact h.not_ge (ef i)
    simp only [d,Function.extend,dite_eq_right hn,id_eq]
  have em (i) : d (f i) = g i := hf.injective.extend_apply _ _ _
  refine ⟨d,eq,em,?_⟩
  intro x hx y hy lt
  rcases hx with hx|⟨i,rfl⟩ <;> rcases hy with hy|⟨j,rfl⟩
  · rwa [eq _ hx,eq _ hy]
  · rw [eq _ hx,em]
    exact hx.trans_le (eg j)
  · exact ((lt.trans hy).not_ge (ef i)).elim
  · rw [em,em]
    exact hg (hf.lt_iff_lt.mp lt)

include laws in
theorem earlier_term (ha : a < b) (hl : Order.IsSuccLimit a) (x : B.hull b)
    (hx : x.val ∈ B.hull a) :
    ∃ t : Terms L (γ+1).ToType b, B.atHull t = x ∧
      (∀ j ∈ t.varFinsetLeft, j < pos ha) ∧
      ∀ d : b.ToType → b.ToType, (∀ j < pos ha, d j = j) →
        t.relabel (Sum.map d id) = t := by
  obtain ⟨t,ht⟩ := B.atHull_surjective a ⟨x.val,hx⟩
  let e := Bank.inc ha.le
  refine ⟨t.relabel (Sum.map e id),?_,?_,?_⟩
  · apply Subtype.ext
    have h := laws.2.2.2.2.2.2.2.1 a b hl ha.le (B.collapseIso E.sep_ok a (Quotient.mk _ t))
    rw [B.hullMap_collapseIso, B.modelMap_mk] at h
    exact h.trans (congrArg Subtype.val ht)
  · intro j hj
    rw [Bank.support_relabel] at hj
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hj
    exact before ha _
  · intro d hd
    rw [Term.relabel_relabel, Sum.map_comp_map]
    have eq : d ∘ e = ⇑e := funext fun i => hd _ (before ha i)
    rw [eq]
    rfl

include laws in
/-- Tail indiscernibility with every parameter of the actual earlier
hull, including nonordinal parameters. -/
theorem hull_tail (ha : a < κ.ord) (hl : Order.IsSuccLimit a)
    (f g : Fin n → κ.ord.ToType)
    (hf : StrictMono f) (hg : StrictMono g)
    (ef : ∀ i, pos ha ≤ f i) (eg : ∀ i, pos ha ≤ g i)
    (φ : language.Formula (Fin m)) (v w : Fin m → ↥(B.hull κ.ord))
    (h : ∀ j, (v j = w j ∧ (v j).val ∈ B.hull a) ∨
      ∃ i, v j = point B (f i) ∧ w j = point B (g i)) :
    @Formula.Realize language _ (structureOn A (B.hull κ.ord)) _ φ v ↔
    @Formula.Realize language _ (structureOn A (B.hull κ.ord)) _ φ w := by
  obtain ⟨d,early,move,mono⟩ := move_tail _ f g hf hg ef eg
  have rep (j) : ∃ t : Terms L (γ+1).ToType κ.ord, B.atHull t = v j ∧
      B.atHull (t.relabel (Sum.map d id)) = w j ∧
      ∀ x ∈ t.varFinsetLeft, x < pos ha ∨ x ∈ Set.range f := by
    rcases h j with ⟨e,hm⟩|⟨i,ev,ew⟩
    · obtain ⟨t,ht,hb,hd⟩ := earlier_term B laws ha hl (v j) hm
      exact ⟨t,ht,by rw [hd d early,ht,e], fun x hx => Or.inl (hb x hx)⟩
    · refine ⟨.var (.inl (f i)),ev.symm,?_,?_⟩
      · simp only [Term.relabel,Sum.map_inl,move]
        exact ew.symm
      · intro x hx
        simp only [Term.varFinsetLeft,Finset.mem_singleton] at hx
        exact Or.inr ⟨i,hx.symm⟩
  choose t ht hw sub using rep
  have eq := formula_relabel B laws φ t d
    (fun i j x hx y hy lt => mono (sub i x hx) (sub j y hy) lt)
  rw [show B.atHull ∘ t = v from funext ht,funext hw] at eq
  exact eq.symm

end Relabel

/-- Two tuples may use the same arbitrary parameters from Y in any
free slots. The moving slots are chosen in the same way from the two
finite increasing portions of C above or at the cut. -/
def TailOver (A X Y : ZFSet.{u}) (C : Set Ordinal.{u}) (a : Ordinal.{u}) : Prop :=
  ∀ {n m : ℕ} (f g : Fin n → Ordinal.{u}), StrictMono f → StrictMono g →
    (∀ i, f i ∈ C ∧ a ≤ f i) → (∀ i, g i ∈ C ∧ a ≤ g i) →
    ∀ (φ : language.Formula (Fin m)) (v w : Fin m → ↥X),
      (∀ j, (v j = w j ∧ (v j).val ∈ Y) ∨
        ∃ i, (v j).val = (f i).toZFSet ∧ (w j).val = (g i).toZFSet) →
      (@Formula.Realize language _ (structureOn A X) _ φ v ↔
       @Formula.Realize language _ (structureOn A X) _ φ w)

theorem index_strict {n : ℕ} {f : Fin n → Ordinal.{u}} (hf : StrictMono f)
    (hb : ∀ i, f i < κ.ord) : StrictMono (fun i => pos (hb i)) :=
  fun _ _ h => Ordinal.ToType.mk.strictMono (hf h)

include laws in
theorem actual_point (ha : a ∈ fixedCuts B) (hb : a < κ.ord) :
    (point B (pos hb)).val = a.toZFSet := by
  obtain ⟨h,-,e⟩ := ha
  exact (point_eq B laws _).symm.trans (congrArg Ordinal.toZFSet e)

include laws H hκ in
theorem fixed_tail (ha : a ∈ fixedCuts B) :
    TailOver A (level A κ.ord) (level A a) (fixedCuts B) a := by
  have c := fixed_club B laws H hκ
  have eq := fixed_hull B laws H ha
  obtain ⟨h,hl,-⟩ := ha
  have aux : TailOver A (B.hull κ.ord) (B.hull a) (fixedCuts B) a := by
    intro n m f g hf hg cf cg φ v w hv
    let f' (i) := pos (c.1 _ (cf i).1)
    let g' (i) := pos (c.1 _ (cg i).1)
    refine hull_tail B laws h hl f' g' (index_strict hf _) (index_strict hg _)
      (fun i => Ordinal.ToType.mk.monotone (cf i).2)
      (fun i => Ordinal.ToType.mk.monotone (cg i).2) φ v w ?_
    intro j
    rcases hv j with he|⟨i,hi,hj⟩
    · exact .inl he
    · exact .inr ⟨i,Subtype.ext (hi.trans (actual_point B laws (cf i).1 _).symm),
        Subtype.ext (hj.trans (actual_point B laws (cg i).1 _).symm)⟩
  intro n m
  exact (congrArg₂ (fun X Y => TailOver A X Y (fixedCuts B) a)
    (full_hull B laws hκ) eq).mp aux

/- Keep the cut predicate in the literal printed form. -/
include laws H in
theorem fixed_restriction (hA : A ⊆ γ.toZFSet) (ha : a ∈ fixedCuts B) :
    A ∩ a.toZFSet = A ∧
      Elementary (A ∩ a.toZFSet) (level (A ∩ a.toZFSet) a) A (level A κ.ord) := by
  have h : A ⊆ a.toZFSet := fun _ hx => (ZFSet.isOrdinal_toZFSet a).mem_trans (hA hx)
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (fixed_early B laws H ha))
  rw [ZFSet.inter_eq_left_of_subset h]
  exact ⟨rfl,fixed_elementary B laws H ha⟩

/- This test uses an actual small member of Vκ. The comparison on the
right is on the full relative structure, with the identical input tuple. -/
include laws H hκ in
theorem internal_cut (hA : A ∈ V κ) (ha : a ∈ fixedCuts B)
    {m k : ℕ} (φ : language.BoundedFormula (Fin m) k)
    (v : Fin m → ↥(level A a)) (w : Fin k → ↥(level A a)) :
    ∃ (sub : level A a ⊆ level A κ.ord) (hd : level A a ∈ V κ),
      Holds κ (satFormula hκ) ![⟨_,hd⟩,⟨_,hA⟩,⟨_,row_mem φ v w hκ hd⟩] ↔
      @BoundedFormula.Realize language _ (structureOn A (level A κ.ord)) _ _ φ
        (inclusion sub ∘ v) (inclusion sub ∘ w) := by
  have hd : level A a ∈ V κ := by
    rw [ZFSet.mem_vonNeumann,H.rank_eq]
    exact (fixed_club B laws H hκ).1 _ ha
  obtain ⟨sub,he⟩ := fixed_elementary B laws H ha
  let := structureOn A (level A a)
  let := structureOn A (level A κ.ord)
  exact ⟨sub,hd,(satisfaction hκ hd hA φ v w).trans
    (elementary_bd (inclusion sub) he φ v w).symm⟩

section Realize
variable {m n : ℕ} {sub : B.hull a ⊆ level A κ.ord}
  (he : ∀ ⦃n : ℕ⦄ (φ : language.Formula (Fin n)) (v : Fin n → ↥(B.hull a)),
    @Formula.Realize language _ (structureOn A (level A κ.ord)) _ φ (inclusion sub ∘ v) ↔
    @Formula.Realize language _ (structureOn A (B.hull a)) _ φ v)

include laws he in
theorem application (k : L.Functions n) (t : Fin n → Terms L (γ+1).ToType a) :
    inclusion sub (B.atHull (.func k t)) = funMap k (inclusion sub ∘ B.atHull ∘ t) := by
  obtain ⟨ψ,hψ⟩ := E.graphs k
  let v : Fin (n+1) → Terms L (γ+1).ToType a := Fin.cons (.func k t) t
  let S := Finset.univ.biUnion fun i => (v i).varFinsetLeft
  let f : a.ToType → Index.{u} := place _ S.countable_toSet
  have hs (i) : (v i).varFinsetLeft ⊆ S := Finset.subset_biUnion_of_mem
    (fun j => (v j).varFinsetLeft) (Finset.mem_univ i)
  have h := (he ψ (B.atHull ∘ v))
  have e := Bank.transfer_formula U E.sep_ok E.witness ψ v hs f (place_strict _ _)
  rw [laws.2.1 a] at e
  have p := h.trans e
  unfold v at p
  rw [Fin.comp_cons,Fin.comp_cons,Fin.comp_cons,hψ,hψ] at p
  exact p.mpr rfl

include laws he in
theorem term_realize (t : Terms L (γ+1).ToType a) :
    inclusion sub (B.atHull t) =
      t.realize (Sum.elim (fun i => inclusion sub (B.atHull (.var (.inl i)))) B.param) := by
  induction t with
  | var j =>
    cases j with
    | inl i => rfl
    | inr i =>
      apply Subtype.ext
      exact (B.collapse_named_le (γ := γ+1) a id laws.1.names (i : Ordinal)
        i.toOrd.property.le i (laws.1.names i)).trans (laws.1.names i).symm
  | func k t ih =>
    rw [application B laws he, Term.realize_func]
    exact congrArg (funMap k) (funext ih)

include laws hκ in
theorem read_original (t : Bank.Test L (γ+1).ToType)
    (x : Fin t.1 → ↥(level A κ.ord))
    (p : Fin t.1 → κ.ord.ToType) (hp : StrictMono p)
    (hx : ∀ j, (point B (p j)).val = (x j).val) :
    B.truth A t ↔
      @Formula.Realize language _ (structureOn A (level A κ.ord)) _ t.2.2.1
        (fun i => (t.2.2.2 i).realize (Sum.elim x B.param)) := by
  obtain ⟨n,m,φ,r⟩ := t
  have full := full_hull B laws hκ
  have refl (Y Z : ZFSet.{u}) (h : Y = Z) : Elementary A Y A Z := by
    subst Z
    exact ⟨fun _ hz => hz, fun _ _ _ => Iff.rfl⟩
  obtain ⟨sub,he⟩ := refl _ _ full
  have h := Bank.truth_iff U E.sep_ok E.witness φ r p hp
  rw [laws.2.1 _,← he φ _] at h
  refine h.trans (iff_of_eq (congrArg
    (fun v => @Formula.Realize language _ (structureOn A (level A κ.ord)) _ φ v) ?_))
  funext i
  change inclusion sub (B.atHull ((r i).relabel (Sum.map p id))) = (r i).realize _
  rw [term_realize B laws he,Term.realize_relabel,Sum.elim_comp_map]
  apply congrArg (fun v => (r i).realize v)
  funext j
  cases j with
  | inl k => exact Subtype.ext (hx k)
  | inr k => rfl

end Realize

theorem Club.tuple (hκ : κ.IsInaccessible) (hc : Club κ C) (n : ℕ) :
    ∃ f : Fin n → Ordinal.{u}, StrictMono f ∧ ∀ i, f i ∈ C := by
  have hinf : C.Infinite := by
    intro fin
    obtain ⟨a,ha,-⟩ := hc.2.1 0 (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).pos
    let s := fin.toFinset
    have hs (b) : b ∈ s ↔ b ∈ C := fin.mem_toFinset
    have ne : s.Nonempty := ⟨a,(hs a).mpr ha⟩
    obtain ⟨b,hb,lt⟩ := hc.2.1 _ (hc.1 _ ((hs _).mp (s.max'_mem ne)))
    exact lt.not_ge (Finset.le_max' s b ((hs b).mpr hb))
  obtain ⟨s,hs,card⟩ := hinf.exists_subset_card_eq n
  exact ⟨s.orderEmbOfFin card,(s.orderEmbOfFin card).strictMono,
    fun i => hs (s.orderEmbOfFin_mem card i)⟩

/-- Evaluation in the actual structure. Both the points and the constants
are assigned their ordinal sets, with no choice of indiscernible bank. -/
def OnTuples (A X : ZFSet.{u}) [L.Structure ↥X] (C : Set Ordinal.{u})
    (t : Bank.Test L (γ+1).ToType) : Prop :=
  ∀ (f : Fin t.1 → Ordinal.{u}), StrictMono f → (∀ i, f i ∈ C) →
    ∀ (hx : ∀ i, (f i).toZFSet ∈ X) (v : (γ+1).ToType → ↥X),
      (∀ i, (v i).val = (i : Ordinal).toZFSet) →
      @Formula.Realize language _ (structureOn A X) _ t.2.2.1
        (fun i => (t.2.2.2 i).realize (Sum.elim (fun j => ⟨_,hx j⟩) v))

def ClubTruth (κ : Cardinal.{u}) (A X : ZFSet.{u}) [L.Structure ↥X]
    (t : Bank.Test L (γ+1).ToType) : Prop :=
  ∃ C, Club κ C ∧ OnTuples A X C t

include laws H hκ in
theorem truth_iff_club (t : Bank.Test L (γ+1).ToType) :
    B.truth A t ↔ ClubTruth κ A (level A κ.ord) t := by
  have hc := fixed_club B laws H hκ
  have agree (f : Fin t.1 → Ordinal.{u}) (hf : StrictMono f)
      (cf : ∀ i, f i ∈ fixedCuts B) (hx : ∀ i, (f i).toZFSet ∈ level A κ.ord) :=
    read_original B laws hκ t (fun j => ⟨_,hx j⟩)
      (fun i => pos (hc.1 _ (cf i))) (index_strict hf _)
      (fun i => actual_point B laws (cf i) _)
  constructor
  · intro ht
    refine ⟨fixedCuts B,hc,?_⟩
    intro f hf cf hx v hv
    have eq : v = B.param :=
      funext fun i => Subtype.ext ((hv i).trans (laws.1.names i).symm)
    subst v
    exact (agree f hf cf hx).mp ht
  · rintro ⟨D,hd,p⟩
    obtain ⟨f,hf,h⟩ := (Club.inter hκ hc hd).tuple hκ t.1
    have hx (i) := (H.toZFSet_mem_iff A).mpr (hc.1 _ (h i).1)
    exact (agree f hf (fun i => (h i).1) hx).mpr
      (p f hf (fun i => (h i).2) hx B.param laws.1.names)

/-- The set of codes, defined from the one structure and its function
interpretations. There is no unbounded sequence among its parameters. -/
def clubTheory (κ : Cardinal.{u}) (A X : ZFSet.{u}) [skolemLanguage.{u}.Structure ↥X]
    (γ : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.sep (fun z => ∃ t, testCode γ t = z ∧ ClubTruth κ A X t) (testUniverse γ)

theorem clubTheory_mem (A X : ZFSet.{u}) [skolemLanguage.{u}.Structure ↥X]
    (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) : clubTheory κ A X γ ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (testUniverse_mem hκ hγ)

section Codes
variable [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  {F : SourceExpansion skolemLanguage (level A κ.ord) A level}
  (R : Bank skolemLanguage (level A κ.ord) (γ+1).ToType) {W : R.Unary A}
  (hr : HullConclusions F R W)

include hr H hκ in
theorem clubTheory_eq : clubTheory κ A (level A κ.ord) γ = testTruth R A := by
  unfold clubTheory testTruth
  refine congrArg (fun p => ZFSet.sep p (testUniverse γ)) ?_
  exact funext fun _ => propext (exists_congr fun t =>
    and_congr_right' (truth_iff_club R hr H hκ t).symm)

include hr H hκ in
theorem theory_independent
    {F' : SourceExpansion skolemLanguage (level A κ.ord) A level}
    (R' : Bank skolemLanguage (level A κ.ord) (γ+1).ToType) {W' : R'.Unary A}
    (hr' : HullConclusions F' R' W') : testTruth R A = testTruth R' A :=
  (clubTheory_eq H hκ R hr).symm.trans (clubTheory_eq H hκ R' hr')

end Codes

section Inner
variable {X Y Z : ZFSet.{u}} {n k : ℕ}

/-- A class cut out in the original model by a formula and a parameter. -/
def inner (A X : ZFSet.{u}) (θ : language.Formula (Fin 2)) (x : X) :=
  ZFSet.sep (fun z => ∃ h : z ∈ X,
    @Formula.Realize language _ (structureOn A X) _ θ ![⟨z,h⟩,x]) X

theorem inner_spec (A X : ZFSet.{u}) (θ : language.Formula (Fin 2)) (x y : X) :
    y.val ∈ inner A X θ x ↔
      @Formula.Realize language _ (structureOn A X) _ θ ![y,x] := by
  refine ⟨fun h => ?_,fun h => ZFSet.mem_sep.mpr ⟨y.property,y.property,h⟩⟩
  obtain ⟨-,_,h⟩ := ZFSet.mem_sep.mp h
  exact h

def up (A X : ZFSet.{u}) (θ : language.Formula (Fin 2)) (x : X) :
    ↥(inner A X θ x) → ↥X := inclusion ZFSet.sep_subset

private def shifted (t : language.Term (Fin n ⊕ Fin k)) :
    language.Term (Fin (n+1) ⊕ Fin k) := t.relabel (Sum.map Fin.succ id)

private def guardAt (θ : language.Formula (Fin 2)) (n k : ℕ) :
    language.BoundedFormula (Fin (n+1)) (k+1) :=
  BoundedFormula.relabel ![Sum.inr (Fin.last k),Sum.inl 0] θ

/-- Read the parameter as a predicate in the inner domain
by replacing the inner predicate atom with membership in slot zero.
Every quantifier is relativized to the given two-place definition. -/
def restrictTo (θ : language.Formula (Fin 2)) :
    ∀ {k : ℕ}, language.BoundedFormula (Fin n) k → language.BoundedFormula (Fin (n+1)) k
  | _, .falsum => .falsum
  | _, .equal s t => .equal (shifted s) (shifted t)
  | _, .rel Rel.mem ts => .rel Rel.mem fun i => shifted (ts i)
  | _, .rel Rel.pred ts => Relations.boundedFormula₂ (L := language) Rel.mem
      (shifted (ts 0)) (.var (.inl 0))
  | _, .imp φ ψ => .imp (restrictTo θ φ) (restrictTo θ ψ)
  | k, .all φ => .all (.imp (guardAt θ n k) (restrictTo θ φ))

variable (θ : language.Formula (Fin 2)) (x : X)

private theorem shifted_val (v : Fin n → ↥(inner A X θ x)) (w : Fin k → ↥(inner A X θ x))
    (t : language.Term (Fin n ⊕ Fin k)) :
    @Term.realize language _ (structureOn A X) _
      (Sum.elim (Fin.cons x (up A X θ x ∘ v)) (up A X θ x ∘ w)) (shifted t) =
    up A X θ x (@Term.realize language _ (structureOn x.val (inner A X θ x)) _
      (Sum.elim v w) t) := by
  cases t with
  | var i =>
    cases i with
    | inl j => simp only [shifted,Term.relabel,Term.realize_var,Sum.map_inl,Sum.elim_inl,Fin.cons_succ,Function.comp_apply]
    | inr j => rfl
  | func f _ => exact Empty.elim f

private theorem guard_spec (v : Fin n → ↥X) (w : Fin k → ↥X) (y : X) :
    @BoundedFormula.Realize language _ (structureOn A X) _ _ (guardAt θ n k)
      (Fin.cons x v) (Fin.snoc w y) ↔ y.val ∈ inner A X θ x := by
  let := structureOn A X
  rw [inner_spec,guardAt,BoundedFormula.realize_relabel]
  have hv : Sum.elim (Fin.cons x v) (Fin.snoc w y ∘ Fin.castAdd 0) ∘
      (![Sum.inr (Fin.last k),Sum.inl 0] : Fin 2 → Fin (n+1) ⊕ Fin (k+1)) = ![y,x] := by
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.snoc_last (α := fun _ => ↥X) y w
    | succ j => rw [Fin.eq_zero j]; rfl
  rw [hv]
  exact iff_of_eq (congrArg (fun w => @BoundedFormula.Realize language _ (structureOn A X)
    _ _ θ ![y,x] w) (Subsingleton.elim _ default))

theorem restriction (φ : language.BoundedFormula (Fin n) k)
    (v : Fin n → ↥(inner A X θ x)) (w : Fin k → ↥(inner A X θ x)) :
    @BoundedFormula.Realize language _ (structureOn A X) _ _ (restrictTo θ φ)
      (Fin.cons x (up A X θ x ∘ v)) (up A X θ x ∘ w) ↔
    @BoundedFormula.Realize language _ (structureOn x.val (inner A X θ x)) _ _ φ v w := by
  induction φ with
  | falsum => exact Iff.rfl
  | equal s t =>
    simp only [restrictTo,BoundedFormula.Realize,shifted_val,Subtype.ext_iff]
    rfl
  | rel R ts =>
    cases R with
    | mem =>
      simp only [restrictTo,BoundedFormula.Realize,shifted_val]
      rfl
    | pred =>
      simp only [restrictTo,BoundedFormula.realize_rel₂,shifted_val,Term.realize_var,
        Sum.elim_inl,Fin.cons_zero]
      rfl
  | imp _ _ ih jh => exact imp_congr (ih w) (jh w)
  | @all k φ ih =>
    simp only [restrictTo,BoundedFormula.realize_all,BoundedFormula.realize_imp,guard_spec]
    have step (z : inner A X θ x) := ih (Fin.snoc w z)
    simp only [Fin.comp_snoc] at step
    exact ⟨fun h z => (step z).mp (h (up A X θ x z) z.property),
      fun h y hy => (step ⟨y.val,hy⟩).mpr (h _)⟩

theorem restriction_formula (φ : language.Formula (Fin n)) (v : Fin n → ↥(inner A X θ x)) :
    @Formula.Realize language _ (structureOn A X) _ (restrictTo θ φ)
      (Fin.cons x (up A X θ x ∘ v)) ↔
    @Formula.Realize language _ (structureOn x.val (inner A X θ x)) _ φ v := by
  have h := restriction θ x φ v default
  rwa [show up A X θ x ∘ (default : Fin 0 → ↥(inner A X θ x)) = default from
    Subsingleton.elim _ _] at h

end Inner

section Transfer
variable {X Y Z : ZFSet.{u}} (θ : language.Formula (Fin 2))

/-- Every definable inner domain restricts by literal intersection.
Its unary predicate is membership in the same earlier parameter. -/
theorem inner_elementary (e : Elementary A Y A X) (s : Y ⊆ X) (x : Y) :
    inner A Y θ x = inner A X θ (inclusion s x) ∩ Y ∧
    Elementary x.val (inner A Y θ x) x.val (inner A X θ (inclusion s x)) := by
  obtain ⟨_,he⟩ := e
  have spec (z : Y) : z.val ∈ inner A X θ (inclusion s x) ↔ z.val ∈ inner A Y θ x := by
    have eq : inclusion s ∘ ![z,x] = ![inclusion s z,inclusion s x] := by
      apply funext
      rw [Fin.forall_fin_two]
      exact ⟨rfl,rfl⟩
    exact (inner_spec A X θ _ (inclusion s z)).trans
      ((eq ▸ he θ ![z,x] : @Formula.Realize language _ (structureOn A X) _ θ
        ![inclusion s z,inclusion s x] ↔ _).trans (inner_spec A Y θ x z).symm)
  have sub : inner A Y θ x ⊆ inner A X θ (inclusion s x) :=
    fun z h => (spec ⟨z,ZFSet.sep_subset h⟩).mpr h
  refine ⟨?_,sub,?_⟩
  · apply ZFSet.ext
    intro z
    rw [ZFSet.mem_inter]
    exact ⟨fun h => ⟨sub h,ZFSet.sep_subset h⟩,fun h => (spec ⟨z,h.2⟩).mp h.1⟩
  · intro n φ v
    have h := he (restrictTo θ φ) (Fin.cons x (up A Y θ x ∘ v))
    rw [Fin.comp_cons] at h
    exact (restriction_formula θ (inclusion s x) φ (inclusion sub ∘ v)).symm.trans
      (h.trans (restriction_formula θ x φ v))

theorem inner_tail (h : TailOver A X Y C a) (x : X) (hx : x.val ∈ Y) :
    TailOver x.val (inner A X θ x) Y C a := by
  intro n m f g hf hg cf cg φ v w hv
  rw [← restriction_formula θ x φ v,← restriction_formula θ x φ w]
  apply h f g hf hg cf cg
  intro j
  cases j using Fin.cases with
  | zero => exact .inl ⟨rfl,hx⟩
  | succ j =>
    rw [Fin.cons_succ,Fin.cons_succ]
    rcases hv j with h|h
    · exact .inl ⟨congrArg (up A X θ x) h.1,h.2⟩
    · exact .inr h

theorem down_elementary (ey : Elementary A Y A X) (ez : Elementary A Z A X) (s : Y ⊆ Z) :
    Elementary A Y A Z := by
  obtain ⟨_,hy⟩ := ey
  obtain ⟨_,hz⟩ := ez
  exact ⟨s,fun _ φ v => (hz φ (inclusion s ∘ v)).symm.trans (hy φ v)⟩

theorem down_tail (e : Elementary A Z A X) (t : TailOver A X Y C a) (s : D ⊆ C) :
    TailOver A Z Y D a := by
  obtain ⟨sub,he⟩ := e
  intro n m f g hf hg cf cg φ v w h
  rw [← he φ v,← he φ w]
  apply t f g hf hg (fun i => ⟨s (cf i).1,(cf i).2⟩) (fun i => ⟨s (cg i).1,(cg i).2⟩)
  intro j
  rcases h j with e|e
  · exact .inl ⟨congrArg (inclusion sub) e.1,e.2⟩
  · exact .inr e

end Transfer

section Earlier
variable {p : Index.{u} ↪ ↥(level A κ.ord)}
  (early : EarlyPoints level A γ κ.ord p)

def cutsOf (p : Index.{u} ↪ ↥(level A κ.ord)) :=
  Set.range (fun i => (p i).val.rank)

include early in
theorem early_tail (c : Index.{u}) :
    TailOver A (level A κ.ord) (p c).val (cutsOf (level := level) (A := A) (κ := κ) p)
      (p c).val.rank := by
  have mono : StrictMono (fun i => (p i).val.rank) := fun _ _ h =>
    ZFSet.rank_lt_of_mem (early.increasing _ _ h)
  intro n m f g hf hg cf cg φ v w h
  choose i hi using fun j => (cf j).1
  choose k hk using fun j => (cg j).1
  have mi : StrictMono i := fun l r h => mono.lt_iff_lt.mp
    ((hi l).trans_lt ((hf h).trans_eq (hi r).symm))
  have mk : StrictMono k := fun l r h => mono.lt_iff_lt.mp
    ((hk l).trans_lt ((hg h).trans_eq (hk r).symm))
  refine early.tail c i k mi mk (fun j => mono.le_iff_le.mp ((cf j).2.trans_eq (hi j).symm))
    (fun j => mono.le_iff_le.mp ((cg j).2.trans_eq (hk j).symm)) φ v w ?_
  intro j
  rcases h j with h|⟨l,hv,hw⟩
  · exact .inl h
  · rw [← hi l,(early.ord _).toZFSet_rank_eq] at hv
    rw [← hk l,(early.ord _).toZFSet_rank_eq] at hw
    exact .inr ⟨l,Subtype.ext hv,Subtype.ext hw⟩

/-- Before any expansion or graph hypothesis, take exactly the cuts of
the unmarked good sequence. Transfer at these cuts uses only the original
predicate, one earlier ordinal parameter and a formula defining the domain. -/
theorem marked_inner (H : LevelObservation level)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
    (hA : A ⊆ γ.toZFSet) (hγ : γ < κ.ord) :
    ∃ p, EarlyPoints level A γ κ.ord p ∧
    ∀ c : Index.{u}, let a := (p c).val.rank
      a < κ.ord ∧ γ < a ∧ A ∩ a.toZFSet = A ∧
      Elementary (A ∩ a.toZFSet) (level (A ∩ a.toZFSet) a) A (level A κ.ord) ∧
      TailOver A (level A κ.ord) a.toZFSet (cutsOf p) a ∧
      ∀ (θ : language.Formula (Fin 2)) (x : level A a), x.val ∈ a.toZFSet →
        ∃ y : level A κ.ord, y.val = x.val ∧
          inner A (level A a) θ x = inner A (level A κ.ord) θ y ∩ level A a ∧
          Elementary x.val (inner A (level A a) θ x) x.val (inner A (level A κ.ord) θ y) ∧
          TailOver x.val (inner A (level A κ.ord) θ y) a.toZFSet (cutsOf p) a := by
  obtain ⟨p,h⟩ := H.early_points good hA hγ
  refine ⟨p,h,fun c => ?_⟩
  let a := (p c).val.rank
  have lt : a < κ.ord := (ZFSet.rank_lt_of_mem (p c).property).trans_eq (H.rank_eq _ _)
  have sub : A ⊆ a.toZFSet := fun _ hx =>
    (ZFSet.isOrdinal_toZFSet a).mem_trans (hA hx) (Ordinal.toZFSet_mem_toZFSet_iff.mpr (h.early c))
  have er := ZFSet.inter_eq_left_of_subset sub
  have ht : TailOver A (level A κ.ord) a.toZFSet (cutsOf p) a := by
    rw [show a.toZFSet = (p c).val from (h.ord c).toZFSet_rank_eq]
    exact early_tail h c
  have he := h.elem c
  refine ⟨lt,h.early c,er,by rw [er]; exact he,ht,?_⟩
  intro θ x hx
  have s := H.monotone A lt.le
  have hi := inner_elementary θ he s x
  exact ⟨inclusion s x,rfl,hi.1,hi.2,inner_tail θ ht _ hx⟩

end Earlier

/- At two true elementary stages, the same tail argument is available
internally in the larger one, with every parameter from the smaller one. -/
include laws H hκ in
theorem between (ha : a ∈ fixedCuts B) (hb : b ∈ fixedCuts B) (ab : a < b) :
    Elementary A (level A a) A (level A b) ∧
    TailOver A (level A b) (level A a) (fixedCuts B ∩ Set.Iio b) a := by
  have ea := fixed_elementary B laws H ha
  have eb := fixed_elementary B laws H hb
  exact ⟨down_elementary ea eb (H.monotone A ab.le),
    down_tail eb (fixed_tail B laws H hκ ha) (fun _ h => h.1)⟩

/- Take one parameter from any earlier cut and keep it fixed throughout.
The bounded domain is the literal intersection with the full domain.
The comparison at right uses the full structure, the test at left uses
only sets in the von Neumann stage. -/
include laws H hκ in
theorem inner_cuts (ha : a ∈ fixedCuts B) (hb : b ∈ fixedCuts B) (ab : a < b)
    (θ : language.Formula (Fin 2)) (x : level A a) :
    ∃ (z : level A b) (y : level A κ.ord) (hx : x.val ∈ V κ),
      z.val = x.val ∧ y.val = x.val ∧
      let D := inner A (level A b) θ z
      let M := inner A (level A κ.ord) θ y
      D = M ∩ level A b ∧ Elementary x.val D x.val M ∧
      TailOver x.val M (level A a) (fixedCuts B) a ∧
      TailOver x.val D (level A a) (fixedCuts B ∩ Set.Iio b) a ∧
      ∃ (s : D ⊆ M) (hd : D ∈ V κ), ∀ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
        (v : Fin m → ↥D) (w : Fin k → ↥D),
        Holds κ (satFormula hκ) ![⟨_,hd⟩,⟨_,hx⟩,⟨_,row_mem φ v w hκ hd⟩] ↔
        @BoundedFormula.Realize language _ (structureOn x.val M) _ _ φ
          (inclusion s ∘ v) (inclusion s ∘ w) := by
  have hbκ := (fixed_club B laws H hκ).1 _ hb
  have mb : level A b ∈ V κ := ZFSet.mem_vonNeumann.mpr ((H.rank_eq _ _).trans_lt hbκ)
  let z := inclusion (H.monotone A ab.le) x
  let s := H.monotone A hbκ.le
  let y := inclusion s z
  let D := inner A (level A b) θ z
  let M := inner A (level A κ.ord) θ y
  have hx : x.val ∈ V κ := (ZFSet.isTransitive_vonNeumann _).mem_trans z.property mb
  have hd : D ∈ V κ := ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset mb
  have innerE := inner_elementary θ (fixed_elementary B laws H hb) s z
  obtain ⟨sub,e⟩ := innerE.2
  refine ⟨z,y,hx,rfl,rfl,innerE.1,innerE.2,inner_tail θ (fixed_tail B laws H hκ ha) y x.property,
    inner_tail θ (between B laws H hκ ha hb ab).2 z x.property,sub,hd,?_⟩
  intro m k φ v w
  let := structureOn x.val D
  let := structureOn x.val M
  exact (satisfaction hκ hd hx φ v w).trans (elementary_bd (inclusion sub) e φ v w).symm

section Compare
variable [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  {F : SourceExpansion skolemLanguage (level A κ.ord) A level}
  (R : Bank skolemLanguage (level A κ.ord) (γ+1).ToType) {W : R.Unary A}
  (hr : HullConclusions F R W)

include hr H hκ in
theorem internal_theory (hγ : γ < κ.ord) (hA : A ∈ V κ) (t : TestIndex γ)
    (ha : a < κ.ord) (p : Fin t.1 → a.ToType) (hp : StrictMono p) :
    (testCode γ t ∈ clubTheory κ A (level A κ.ord) γ ↔
      ClubTruth κ A (level A κ.ord) t) ∧
    (ClubTruth κ A (level A κ.ord) t ↔ Holds κ (satFormula hκ)
      ![⟨_,small_hull R hκ hγ ha⟩,⟨_,hA⟩,⟨_,testRow_mem R hκ hγ ha t p⟩]) := by
  rw [clubTheory_eq H hκ R hr]
  have h := (testCode_mem_truth R A t).trans (truth_iff_club R hr H hκ t)
  exact ⟨h,h.symm.trans (test_satisfaction R hκ hγ ha W F.sep_ok F.witness
    (hr.2.1 a) hA t p hp)⟩

end Compare

section Reflection
open Presentation

/-- Witnesses for all one-variable existential questions with the indicated
finite parameter tuples. No well-order or graph is assumed for either level. -/
def Collect (A X Y Z : ZFSet.{u}) : Prop :=
  ∀ {n : ℕ} (φ : language.Formula (Fin (n+1))) (v : Fin n → ↥X),
    (∀ i, (v i).val ∈ Y) →
    (∃ x : X, @Formula.Realize language _ (structureOn A X) _ φ (Fin.cons x v)) →
    ∃ x : X, x.val ∈ Z ∧ @Formula.Realize language _ (structureOn A X) _ φ (Fin.cons x v)

variable {X Y : ZFSet.{u}} {m n : ℕ}

private theorem project_term [language.Structure ↥X] [language.Structure ↥Y]
    (s : Y ⊆ X) (v : Fin m → ↥Y) (w : Fin n → ↥Y)
    (t : language.Term (Fin m ⊕ Fin n)) :
    (t.realize (Sum.elim (inclusion s ∘ v) (inclusion s ∘ w))).val =
      (t.realize (Sum.elim v w)).val := by
  cases t with
  | var i => cases i <;> rfl
  | func f _ => exact Empty.elim f

theorem reflect_bd (s : Y ⊆ X) (c : Collect A X Y Y)
    (φ : language.BoundedFormula (Fin m) n) (v : Fin m → ↥Y) (w : Fin n → ↥Y) :
    @BoundedFormula.Realize language _ (structureOn A X) _ _ φ (inclusion s ∘ v) (inclusion s ∘ w) ↔
      @BoundedFormula.Realize language _ (structureOn A Y) _ _ φ v w := by
  let := structureOn A X
  let := structureOn A Y
  induction φ with
  | falsum => exact Iff.rfl
  | equal t r => simp only [BoundedFormula.Realize,Subtype.ext_iff,project_term]
  | rel R ts =>
    cases R with
    | mem =>
      change ((ts 0).realize (Sum.elim (inclusion s ∘ v) (inclusion s ∘ w))).val ∈
        ((ts 1).realize (Sum.elim (inclusion s ∘ v) (inclusion s ∘ w))).val ↔ _
      rw [project_term,project_term]
      rfl
    | pred =>
      change ((ts 0).realize (Sum.elim (inclusion s ∘ v) (inclusion s ∘ w))).val ∈ A ↔ _
      rw [project_term]
      rfl
  | imp _ _ ih jh => exact imp_congr (ih w) (jh w)
  | @all n φ ih =>
    have step (y : Y) := ih (Fin.snoc w y)
    simp only [Fin.comp_snoc] at step
    constructor
    · exact fun h y => (step y).mp (h _)
    · intro h x
      by_contra hn
      obtain ⟨ψ,eq⟩ := counterexample A X φ
      let r := Fin.append (inclusion s ∘ v) (inclusion s ∘ w)
      have hr (i) : (r i).val ∈ Y := by
        cases i using Fin.addCases with
        | left i => simp only [r,Fin.append_left]; exact (v i).property
        | right j => simp only [r,Fin.append_right]; exact (w j).property
      obtain ⟨z,hz,he⟩ := c ψ r hr ⟨x,(eq _ _ _).mpr hn⟩
      exact (eq _ _ z).mp he ((step ⟨_,hz⟩).mpr (h _))

theorem reflect_level (s : Y ⊆ X) (c : Collect A X Y Y) : Elementary A Y A X := by
  refine ⟨s,?_⟩
  intro m φ v
  have e := reflect_bd s c φ v default
  rw [Unique.eq_default (inclusion s ∘ (default : Fin 0 → ↥Y))] at e
  exact e

abbrev Questions (Y : ZFSet.{u}) :=
  Σ n, skolemLanguage.{u}.Functions n × (Fin n → Y.card.ord.ToType)

theorem questions_lt (hκ : κ.IsInaccessible) (hy : Y ∈ V κ) : #(Questions Y) < κ := by
  have cy : Y.card < κ :=
    (ZFSet.card_mono ((transitive Y).subset_of_mem (root_mem Y))).trans_lt (small hκ hy).2
  rw [Questions,Cardinal.mk_sigma]
  refine Cardinal.sum_lt_lift_of_isRegular.{0,u} hκ.isRegular
    (by rw [Cardinal.mk_nat,Cardinal.lift_aleph0]; exact hκ.aleph0_lt) ?_
  intro n
  have c : #(skolemLanguage.{u}.Functions n) < κ :=
    (Cardinal.mk_le_of_injective (f := fun f : skolemLanguage.{u}.Functions n =>
      (⟨n,f⟩ : Σ k, skolemLanguage.{u}.Functions k))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)).trans_lt (small_skolemLanguage hκ)
  rw [Cardinal.mk_prod,Cardinal.lift_id,Cardinal.lift_id]
  refine Cardinal.mul_lt_of_lt hκ.aleph0_lt.le c ?_
  rw [Cardinal.mk_arrow,Cardinal.lift_uzero,Cardinal.mk_fin,Cardinal.lift_natCast,
    Cardinal.power_natCast,Cardinal.mk_ord_toType]
  clear c
  induction n with
  | zero => rw [pow_zero]; exact Cardinal.one_lt_aleph0.trans hκ.aleph0_lt
  | succ _ ih => rw [pow_succ]; exact Cardinal.mul_lt_of_lt hκ.aleph0_lt.le ih cy

include H hκ in
theorem collect_above (A : ZFSet.{u}) (ha : a < κ.ord) :
    ∃ b < κ.ord, a < b ∧ Collect A (level A κ.ord) (level A a) (level A b) := by
  let X := level A κ.ord
  let Y := level A a
  let s : Y ⊆ X := H.monotone _ ha.le
  let e := enumerate Y
  let := structureOn A X
  have lim := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  have hy : Y ∈ V κ := ZFSet.mem_vonNeumann.mpr ((H.rank_eq _ _).trans_lt ha)
  let P (q : Questions Y) (x : X) :=
    q.2.1.down.Realize (Fin.cons x (inclusion s ∘ e ∘ q.2.2))
  have pick (q) : ∃ i < κ.ord, (∃ x, P q x) → ∃ x : X, x.val ∈ level A i ∧ P q x := by
    by_cases h : ∃ x, P q x
    · obtain ⟨x,hx⟩ := h
      have m : x.val ∈ level A κ.ord := x.property
      rw [H.limit _ _ lim] at m
      obtain ⟨i,hi⟩ := ZFSet.mem_iUnion.mp m
      exact ⟨i.val,i.property,fun _ => ⟨x,hi,hx⟩⟩
    · exact ⟨a,ha,fun t => (h t).elim⟩
  choose f hf using pick
  let b := max (Order.succ a) (⨆ q, f q)
  have hb : b < κ.ord := max_lt (lim.succ_lt ha)
    (Ordinal.iSup_lt_of_lt_cof ((questions_lt hκ hy).trans_le hκ.le_cof_ord)
      (fun q => (hf q).1))
  refine ⟨b,hb,(Order.lt_succ a).trans_le (le_max_left _ _),?_⟩
  intro n φ v hv h
  let u : Fin n → Y.card.ord.ToType := fun i => e.symm ⟨(v i).val,hv i⟩
  let q : Questions Y := ⟨n,⟨φ⟩,u⟩
  have eq : inclusion s ∘ e ∘ u = v := by
    funext i
    simp only [Function.comp_apply,u,Equiv.apply_symm_apply]
    rfl
  have he (x : X) : P q x ↔ φ.Realize (Fin.cons x v) := by
    change φ.Realize (Fin.cons x (inclusion s ∘ e ∘ u)) ↔ _
    rw [eq]
  obtain ⟨x,hx,hp⟩ := (hf q).2 ((exists_congr he).mpr h)
  exact ⟨x,H.monotone A ((Ordinal.le_iSup f q).trans (le_max_right _ _)) hx,(he x).mp hp⟩

end Reflection

/-- A reflection club exists for an arbitrary set predicate. It is
constructed independently of goodness, indiscernibles and the bank. -/
def reflecting (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u})
    (A : ZFSet.{u}) (κ : Cardinal.{u}) : Set Ordinal.{u} :=
  {d | d < κ.ord ∧ Order.IsSuccLimit d ∧
    ∀ i < d, Collect A (level A κ.ord) (level A i) (level A d)}

include H hκ in
theorem reflecting_club (A : ZFSet.{u}) : Club κ (reflecting level A κ) := by
  refine ⟨fun _ h => h.1,?_,?_⟩
  · intro i hi
    choose f hf using fun j : κ.ord.ToType => collect_above H hκ A (a := (j : Ordinal))
      j.toOrd.property
    let g (j) := pos (hf j).1
    have eq (j) : (g j : Ordinal) = f j := pos_val _
    have lt (j) : j < g j := (@Ordinal.ToType.mk κ.ord).symm.lt_iff_lt.mp
      ((hf j).2.1.trans_eq (eq j).symm)
    obtain ⟨d,hd,id,hl,mid⟩ := iteration hκ g lt hi
    refine ⟨d,⟨hd,hl,?_⟩,id⟩
    intro a ha n φ v hv e
    obtain ⟨j,aj,jd⟩ := mid _ ha
    obtain ⟨x,hx,hφ⟩ := (hf j).2.2 φ v (fun l => H.monotone A aj.le (hv l)) e
    rw [eq] at jd
    exact ⟨x,H.monotone A jd.le hx,hφ⟩
  · intro d hd hl mid
    refine ⟨hd,hl,?_⟩
    intro a ha n φ v hv e
    obtain ⟨b,hb,ab,bd⟩ := mid _ ha
    obtain ⟨x,hx,hφ⟩ := hb.2.2 _ ab φ v hv e
    exact ⟨x,H.monotone A bd.le hx,hφ⟩

include H in
theorem reflecting_elementary (h : a ∈ reflecting level A κ) :
    Elementary A (level A a) A (level A κ.ord) := by
  classical
  apply reflect_level (H.monotone _ h.1.le)
  intro n φ v hv e
  have small (j) : ∃ i < a, (v j).val ∈ level A i := by
    have hj := hv j
    rw [H.limit A a h.2.1] at hj
    obtain ⟨i,hi⟩ := ZFSet.mem_iUnion.mp hj
    exact ⟨i.val,i.property,hi⟩
  choose f hf using small
  by_cases ne : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨j,-,hj⟩ := Finset.univ.exists_max_image f ne
    exact h.2.2 _ (hf j).1 φ v (fun k =>
      H.monotone A (hj k (Finset.mem_univ k)) (hf k).2) e
  · exact h.2.2 _ h.2.1.pos φ v (fun i => (ne ⟨i,Finset.mem_univ i⟩).elim) e

/- The marked predicate tests are evaluated on the actual levels of
the decoded predicate x. Those levels are not asserted to equal any
of the coding predicate's hulls. -/
include H hκ in
theorem marked_reflection (x : V κ) (hg : γ < κ.ord) (hA : A ∈ V κ)
    {T : ZFSet.{u}} (hT : T ∈ V κ) (ht : T.IsTransitive) (hx : x.val ∈ T)
    (e : γ.ToType ≃ ↥T) (D : γ.ToType → γ.ToType → Prop)
    (he : ∀ i j, D i j ↔ (e i).val ∈ (e j).val)
    (r : γ.ToType) (hr : (e r).val = x.val) (code : A = Presentation.ordinalTrack D r)
    (ha : a ∈ reflecting level x.val κ) :
    ∃ (sub : level x.val a ⊆ level x.val κ.ord) (hd : level x.val a ∈ V κ),
      ∀ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
        (v : Fin m → ↥(level x.val a)) (w : Fin k → ↥(level x.val a)),
        Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd φ v w) ↔
          @BoundedFormula.Realize language _ (structureOn x.val (level x.val κ.ord)) _ _ φ
            (inclusion sub ∘ v) (inclusion sub ∘ w) := by
  have hd : level x.val a ∈ V κ := ZFSet.mem_vonNeumann.mpr ((H.rank_eq _ _).trans_lt ha.1)
  obtain ⟨sub,elem⟩ := reflecting_elementary H ha
  let := structureOn x.val (level x.val a)
  let := structureOn x.val (level x.val κ.ord)
  refine ⟨sub,hd,?_⟩
  intro m k φ v w
  have read := marked_satisfaction e D he hκ hg hT ht r hx hr hA code x hd φ v w
  exact (read.trans (and_iff_right rfl)).trans
    (elementary_bd (inclusion sub) elem φ v w).symm

/-- Ordinal arguments with repetitions, arbitrary slot order, unused
points and names through δ. All arities include zero. -/
structure Query (δ : Ordinal.{u}) where
  n : ℕ
  m : ℕ
  φ : language.Formula (Fin m)
  arg : Fin m → Fin n ⊕ (δ+1).ToType

namespace Query
variable {δ : Ordinal.{u}} (q : Query δ)

def asTest : TestIndex δ := ⟨q.n,q.m,q.φ,fun j => .var (q.arg j)⟩

theorem asTest_injective : Function.Injective (@asTest.{u} δ) := by
  rintro ⟨n,m,φ,s⟩ ⟨n',m',ψ,t⟩ h
  simp only [asTest,Sigma.mk.injEq] at h
  obtain ⟨rfl,e⟩ := h
  have e := eq_of_heq e
  obtain ⟨rfl,e'⟩ := Sigma.mk.inj e
  obtain ⟨rfl,r⟩ := Prod.mk.inj (eq_of_heq e')
  have eq : s = t := funext fun i => Term.var.inj (congrFun r i)
  rw [eq]

def input (f : Fin q.n → Ordinal.{u}) (j : Fin q.m) :=
  (Sum.elim f (fun i : (δ+1).ToType => (i : Ordinal)) (q.arg j)).toZFSet

theorem available (H : LevelObservation level) (A : ZFSet.{u})
    (hδ : δ < a) (f : Fin q.n → Ordinal.{u}) (hf : ∀ i, f i < a) (j) :
    q.input f j ∈ level A a := by
  unfold input
  apply (H.toZFSet_mem_iff _).mpr
  cases q.arg j with
  | inl i => exact hf i
  | inr i =>
    have ht : (i : Ordinal) < δ + 1 := i.toOrd.property
    have ht := ht.trans_eq (Order.succ_eq_add_one δ).symm
    exact (Order.lt_succ_iff.mp ht).trans_lt hδ

/-- A property of the full predicate structure without a chosen sequence. -/
def full (κ : Cardinal.{u}) (A X : ZFSet.{u}) : Prop :=
  ∃ C, Club κ C ∧ ∀ (f : Fin q.n → Ordinal.{u}), StrictMono f → (∀ i, f i ∈ C) →
    ∀ v : Fin q.m → ↥X, (∀ j, (v j).val = q.input f j) →
      @Formula.Realize language _ (structureOn A X) _ q.φ v

/-- The level domains used here are for x itself. Every test on a row is
the checked membership formula in Vκ using the marked coding predicate A.
The club quantifier remains external. -/
def stages (level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}) (hκ : κ.IsInaccessible)
    (hg : γ < κ.ord) (hA : A ∈ V κ) (x : V κ) : Prop :=
  ∃ C, Club κ C ∧ ∀ b ∈ C, δ < b ∧ ∃ hd : level x.val b ∈ V κ,
    ∀ (f : Fin q.n → Ordinal.{u}), StrictMono f → (∀ i, f i ∈ C ∧ f i < b) →
    ∀ v : Fin q.m → ↥(level x.val b), (∀ j, (v j).val = q.input f j) →
      Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd q.φ v default)

end Query

theorem Club.above (hc : Club κ C) (ha : a < κ.ord) : Club κ (C ∩ Set.Ioi a) := by
  refine ⟨fun i h => hc.1 i h.1,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,h⟩ := hc.2.1 _ (max_lt ha hi)
    exact ⟨j,⟨hj,(le_max_left _ _).trans_lt h⟩,(le_max_right _ _).trans_lt h⟩
  · intro d hd hl mid
    obtain ⟨j,hj,-,jd⟩ := mid _ hl.pos
    refine ⟨hc.2.2 d hd hl ?_,lt_trans hj.2 jd⟩
    intro i hi
    obtain ⟨k,hk,t⟩ := mid i hi
    exact ⟨k,hk.1,t⟩

theorem Club.beyond (hκ : κ.IsInaccessible) (hc : Club κ C) {n : ℕ}
    (f : Fin n → Ordinal.{u}) (hf : ∀ i, f i ∈ C) :
    ∃ b ∈ C, ∀ i, f i < b := by
  by_cases ne : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨j,-,hj⟩ := Finset.univ.exists_max_image f ne
    obtain ⟨b,hb,lt⟩ := hc.2.1 _ (hc.1 _ (hf j))
    exact ⟨b,hb,fun i => (hj i (Finset.mem_univ i)).trans_lt lt⟩
  · obtain ⟨b,hb,-⟩ := hc.2.1 _ (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).pos
    exact ⟨b,hb,fun i => (ne ⟨i,Finset.mem_univ i⟩).elim⟩

section Decoded
open Presentation
variable {δ : Ordinal.{u}} (x : V κ) (hg : γ < κ.ord) (hA : A ∈ V κ)
    {T : ZFSet.{u}} (hT : T ∈ V κ) (ht : T.IsTransitive) (hx : x.val ∈ T)
    (e : γ.ToType ≃ ↥T) (D : γ.ToType → γ.ToType → Prop)
    (he : ∀ i j, D i j ↔ (e i).val ∈ (e j).val)
    (r : γ.ToType) (hr : (e r).val = x.val) (code : A = ordinalTrack D r)

include H hT ht hx e he hr code in
theorem true_stages (hδ : δ < κ.ord) (q : Query δ) :
    q.full κ x.val (level x.val κ.ord) ↔ q.stages level hκ hg hA x := by
  have hc := reflecting_club H hκ x.val
  have read (a) (ha : a ∈ reflecting level x.val κ) :=
    marked_reflection H hκ x hg hA hT ht hx e D he r hr code ha
  constructor
  · rintro ⟨C,c,h⟩
    have hd := (Club.inter hκ c hc).above hδ
    refine ⟨_,hd,?_⟩
    intro b hb
    obtain ⟨s,hy,eq⟩ := read b hb.1.2
    refine ⟨hb.2,hy,?_⟩
    intro f hf cf v hv
    have z := eq q.m 0 q.φ v default
    rw [Unique.eq_default (inclusion s ∘ (default : Fin 0 → ↥(level x.val b)))] at z
    exact z.mpr (h f hf (fun i => (cf i).1.1.1) _ hv)
  · rintro ⟨C,c,h⟩
    have hd := Club.inter hκ c hc
    refine ⟨_,hd,?_⟩
    intro f hf cf v hv
    obtain ⟨b,hb,lt⟩ := hd.beyond hκ f cf
    obtain ⟨s,hy,eq⟩ := read b hb.2
    obtain ⟨db,_hy,claim⟩ := h b hb.1
    let w : Fin q.m → ↥(level x.val b) := fun j => ⟨_,q.available H x.val db f lt j⟩
    have z := eq q.m 0 q.φ w default
    rw [Unique.eq_default (inclusion s ∘ (default : Fin 0 → ↥(level x.val b)))] at z
    have e : v = inclusion s ∘ w := funext fun j => Subtype.ext (hv j)
    rw [e]
    exact z.mp (claim f hf (fun i => ⟨(cf i).1,lt i⟩) w (fun _ => rfl))

end Decoded

/-- The bounded set of all true ordinal queries, for any predicate.
No completeness of this set is built into the definition. -/
def ordinalTheory (κ : Cardinal.{u}) (A X : ZFSet.{u}) (δ : Ordinal.{u}) :=
  ZFSet.sep (fun z => ∃ q : Query δ, testCode δ q.asTest = z ∧ q.full κ A X) (testUniverse δ)

theorem ordinalTheory_mem (A X : ZFSet.{u}) (hκ : κ.IsInaccessible) (hg : γ < κ.ord) :
    ordinalTheory κ A X γ ∈ V κ :=
  ZFSet.mem_vonNeumann_of_subset ZFSet.sep_subset (testUniverse_mem hκ hg)

theorem ordinalTheory_read (A X : ZFSet.{u}) (q : Query γ) :
    testCode γ q.asTest ∈ ordinalTheory κ A X γ ↔ q.full κ A X := by
  constructor
  · intro h
    obtain ⟨_,r,e,h⟩ := ZFSet.mem_sep.mp h
    exact Query.asTest_injective (testCode_injective γ e) ▸ h
  · exact fun h => ZFSet.mem_sep.mpr ⟨ZFSet.mem_range_self _,q,rfl,h⟩

/-- A translation into the purely relational language with finite slots.
All graph formulas interpret the same function symbols on the full domain.
No new witnesses are added to the indiscernible type. -/
theorem translate {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
    (G : FunctionGraphs skolemLanguage X A) (t : TestIndex γ) :
    ∃ (m : ℕ) (ψ : language.Formula (Fin m)) (g : Fin m → Fin t.1 ⊕ (γ+1).ToType),
    ∀ v : Fin t.1 ⊕ (γ+1).ToType → ↥X,
      @Formula.Realize language _ (structureOn A X) _ ψ (v ∘ g) ↔
      @Formula.Realize language _ (structureOn A X) _ t.2.2.1
        (fun i => (t.2.2.2 i).realize v) := by
  classical
  let := structureOn A X
  obtain ⟨n,m,φ,r⟩ := t
  let I := Fin n ⊕ (γ+1).ToType
  choose θ hθ using fun i => G.graph (r i) (J := I ⊕ Fin m) Sum.inl (.inr i)
  let χ : language.Formula I := ((φ.relabel Sum.inr) ⊓ Formula.iInf θ).iExs (Fin m)
  let e := Fintype.equivFin ↥χ.freeVarFinset
  refine ⟨_,χ.restrictFreeVar e,fun i => (e.symm i).val,fun v => ?_⟩
  have h : Formula.Realize (χ.restrictFreeVar e) (v ∘ fun i => (e.symm i).val) ↔ χ.Realize v := by
    unfold Formula.Realize
    exact BoundedFormula.realize_restrictFreeVar v (by simp)
  refine h.trans ?_
  simp only [χ,Formula.realize_iExs,Formula.realize_inf,Formula.realize_relabel,
    Formula.realize_iInf,hθ,Sum.elim_inr,Sum.elim_comp_inl,Sum.elim_comp_inr]
  constructor
  · rintro ⟨w,hw,he⟩
    exact (funext he : w = fun i => (r i).realize v) ▸ hw
  · exact fun h => ⟨_,h,fun _ => rfl⟩

section Reduction
variable {X : ZFSet.{u}} [skolemLanguage.{u}.Structure ↥X]
  (G : FunctionGraphs skolemLanguage X A)

def reduceTest (t : TestIndex γ) : Query γ :=
  ⟨t.1,(translate G t).choose,(translate G t).choose_spec.choose,
    (translate G t).choose_spec.choose_spec.choose⟩

def reductions (γ : Ordinal.{u}) : ZFSet.{u} :=
  graph (testCode γ) (fun t => testCode γ (reduceTest G t).asTest)

theorem reductions_mem (hκ : κ.IsInaccessible) (hγ : γ < κ.ord) : reductions G γ ∈ V κ :=
  graph_mem hκ (Bank.test_card_lt hκ (parameter_card_lt hκ hγ) (small_skolemLanguage hκ))
    (testCode_mem hκ hγ) (fun _ => testCode_mem hκ hγ _)

theorem reductions_read (t : TestIndex γ) (z : ZFSet.{u}) :
    ZFSet.pair (testCode γ t) z ∈ reductions G γ ↔
      testCode γ (reduceTest G t).asTest = z :=
  graph_read (testCode_injective γ) _ t z

end Reduction

section Direct
variable [skolemLanguage.{u}.Structure ↥(level A κ.ord)]
  (G : FunctionGraphs skolemLanguage (level A κ.ord) A)

include H in
theorem reduction_correct (hγ : γ < κ.ord) (t : TestIndex γ) :
    ClubTruth κ A (level A κ.ord) t ↔ (reduceTest G t).full κ A (level A κ.ord) := by
  let q := reduceTest G t
  let X := level A κ.ord
  let := structureOn A X
  have tr (v : Fin t.1 ⊕ (γ+1).ToType → ↥X) :
      q.φ.Realize (v ∘ q.arg) ↔ t.2.2.1.Realize (fun i => (t.2.2.2 i).realize v) :=
    (translate G t).choose_spec.choose_spec.choose_spec v
  have input (f : Fin t.1 → Ordinal.{u}) (x : Fin t.1 → ↥X)
      (hx : ∀ i, (x i).val = (f i).toZFSet) (v : (γ+1).ToType → ↥X)
      (hv : ∀ i, (v i).val = (i : Ordinal).toZFSet) (j : Fin q.m) :
      ((Sum.elim x v ∘ q.arg) j).val = q.input f j := by
    unfold Query.input Function.comp
    cases q.arg j with
    | inl i => exact hx i
    | inr i => exact hv i
  constructor
  · rintro ⟨C,hc,ht⟩
    refine ⟨C,hc,?_⟩
    intro f hf cf w hw
    have hx (j) := (H.toZFSet_mem_iff A).mpr (hc.1 _ (cf j))
    let x : Fin t.1 → ↥X := fun i => ⟨_,hx i⟩
    let v : (γ+1).ToType → ↥X := fun i =>
      ⟨(i : Ordinal).toZFSet,(H.toZFSet_mem_iff A).mpr
        ((Order.lt_succ_iff.mp (i.toOrd.property.trans_eq
          (Order.succ_eq_add_one γ).symm)).trans_lt hγ)⟩
    have eq : w = Sum.elim x v ∘ q.arg := funext fun j => Subtype.ext
      ((hw j).trans (input f x (fun _ => rfl) v (fun _ => rfl) j).symm)
    rw [eq]
    exact (tr _).mpr (ht f hf cf hx v (fun _ => rfl))
  · rintro ⟨C,hc,ht⟩
    refine ⟨C,hc,?_⟩
    intro f hf cf hx v hv
    exact (tr _).mp (ht f hf cf _ (input f (fun j => ⟨_,hx j⟩) (fun _ => rfl) v hv))

include H in
theorem reduction_read (hγ : γ < κ.ord) (t : TestIndex γ) :
    testCode γ t ∈ clubTheory κ A (level A κ.ord) γ ↔
      ∃ z ∈ ordinalTheory κ A (level A κ.ord) γ, ZFSet.pair (testCode γ t) z ∈ reductions G γ := by
  constructor
  · intro h
    obtain ⟨_,s,eq,hs⟩ := ZFSet.mem_sep.mp h
    obtain rfl := testCode_injective γ eq
    exact ⟨_,(ordinalTheory_read _ _ _).mpr ((reduction_correct H G hγ s).mp hs),
      (reductions_read G s _).mpr rfl⟩
  · rintro ⟨z,hz,h⟩
    obtain rfl := (reductions_read G t _).mp h
    exact ZFSet.mem_sep.mpr ⟨ZFSet.mem_range_self _,t,rfl,(reduction_correct H G hγ t).mpr
      ((ordinalTheory_read _ _ _).mp hz)⟩

end Direct

def Query.neg (q : Query γ) : Query γ := ⟨q.n,q.m,q.φ.not,q.arg⟩

/- Even without indiscernibles for a predicate, the two club readings
cannot both hold. The intersection works also for empty tuples. -/
include H hκ in
theorem consistent (A : ZFSet.{u}) (hg : γ < κ.ord) (q : Query γ) :
    q.neg.full κ A (level A κ.ord) → ¬q.full κ A (level A κ.ord) := by
  rintro ⟨C,hc,neg⟩ ⟨D,hd,pos⟩
  obtain ⟨f,hf,cf⟩ := (Club.inter hκ hc hd).tuple hκ q.n
  let v : Fin q.m → ↥(level A κ.ord) :=
    fun j => ⟨_,q.available H A hg f (fun i => hd.1 _ (cf i).2) j⟩
  let := structureOn A (level A κ.ord)
  exact Formula.realize_not.mp (neg f hf (fun i => (cf i).1) v (fun _ => rfl))
    (pos f hf (fun i => (cf i).2) v (fun _ => rfl))

include laws H hκ in
theorem query_truth (q : Query γ) :
    q.full κ A (level A κ.ord) ↔
      B.truth A ⟨q.n,q.m,q.φ,fun j => .var (q.arg j)⟩ := by
  rw [truth_iff_club B laws H hκ]
  constructor
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    intro f hf cf hx v hv
    let x : Fin q.n → ↥(level A κ.ord) := fun i => ⟨_,hx i⟩
    apply h f hf cf (Sum.elim x v ∘ q.arg)
    intro j
    unfold Query.input Function.comp
    cases q.arg j with
    | inl i => rfl
    | inr i => exact hv i
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    intro f hf cf v hv
    have hx (i) := (H.toZFSet_mem_iff A).mpr (hc.1 _ (cf i))
    let x : Fin q.n → ↥(level A κ.ord) := fun i => ⟨_,hx i⟩
    have eq : v = Sum.elim x B.param ∘ q.arg := by
      funext j
      apply Subtype.ext
      rw [hv]
      unfold Query.input Function.comp
      cases q.arg j with
      | inl i => rfl
      | inr i => exact (laws.1.names i).symm
    rw [eq]
    exact h f hf cf hx B.param laws.1.names

include laws H hκ in
theorem decided (q : Query γ) :
    q.neg.full κ A (level A κ.ord) ↔ ¬q.full κ A (level A κ.ord) := by
  rw [query_truth B laws H hκ,query_truth B laws H hκ]
  exact Bank.truth_negation U E.sep_ok E.witness q.φ (fun j => .var (q.arg j))

/-- Restricted to the coding predicate, one and the same C works for
all relational queries and all choices of the increasing tuple.
At every cut shared with the reflection club for x, also test the
actual x-level by the rooted membership interpretation. -/
def jointCuts (x : V κ) := fixedCuts B ∩ reflecting level x.val κ

include laws H hκ in
theorem joint_club (x : V κ) : Club κ (jointCuts B x) :=
  Club.inter hκ (fixed_club B laws H hκ) (reflecting_club H hκ x.val)

include laws H hκ in
theorem uniform (x : V κ) (q : Query γ) (f : Fin q.n → Ordinal.{u}) (hf : StrictMono f)
    (cf : ∀ j, f j ∈ jointCuts B x) (v : Fin q.m → ↥(level A κ.ord))
    (hv : ∀ j, (v j).val = q.input f j) :
    q.full κ A (level A κ.ord) ↔
      @Formula.Realize language _ (structureOn A (level A κ.ord)) _ q.φ v := by
  have hc := joint_club B laws H hκ x
  let z : Fin q.n → ↥(level A κ.ord) :=
    fun j => ⟨_,(H.toZFSet_mem_iff A).mpr (hc.1 _ (cf j))⟩
  let p (j) := pos (hc.1 _ (cf j))
  let t : Bank.Test L (γ+1).ToType := ⟨q.n,q.m,q.φ,fun j => .var (q.arg j)⟩
  have hr := read_original B laws hκ t z p (index_strict hf _)
    (fun j => actual_point B laws (cf j).1 _)
  have eq : v = Sum.elim z B.param ∘ q.arg := by
    funext j
    apply Subtype.ext
    rw [hv]
    unfold Query.input Function.comp
    cases q.arg j with
    | inl i => rfl
    | inr i => exact (laws.1.names i).symm
  rw [eq]
  exact (query_truth B laws H hκ q).trans hr

end
end IU.CardinalFoundation.IndiscernibleClub

namespace IU.CardinalFoundation
open FirstOrder FirstOrder.Language Relative IndiscernibleTerms Mark Presentation Inside
open IndiscernibleClub
open scoped Ordinal Cardinal
universe u
noncomputable section

/-- The same rooted presentation serves both comparisons. For the decoded
predicate we have actual reflection and a set of club truths, read using
membership on its own small levels. For the coding predicate the additional
source definitions yield a simultaneous club of indiscernibles, a decision
of every query and agreement with the original internal term tests.
No decision of every query for the decoded predicate is asserted. -/
theorem IUActualIndiscernibleClubTheory
    {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} {κ : Cardinal.{u}}
    (H : LevelObservation level) (hκ : κ.IsInaccessible)
    (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord) (x : V κ) :
    ∃ (T : ZFSet.{u}) (_ : T ∈ V κ), T.IsTransitive ∧ x.val ∈ T ∧
      (∀ Y : ZFSet.{u}, Y.IsTransitive → x.val ∈ Y → T ⊆ Y) ∧
      ∃ (γ : Ordinal.{u}) (hg : γ < κ.ord), γ = T.card.ord ∧
      ∃ (e : γ.ToType ≃ ↥T) (r : γ.ToType) (D : γ.ToType → γ.ToType → Prop),
        (e r).val = x.val ∧ (∀ i j, D i j ↔ (e i).val ∈ (e j).val) ∧
        (∀ y : V κ, Holds κ rootFormula
          ![⟨_,ord_mem hg⟩,⟨_,ordRelation_mem hκ hg D⟩,⟨_,position_mem hg r⟩,y] ↔ y = x) ∧
      ∃ (A : ZFSet.{u}) (δ : Ordinal.{u}) (hδ : δ < κ.ord) (hA : A ∈ V κ),
        A = ordinalTrack D r ∧ δ = tag (γ * γ) γ ∧ A ⊆ δ.toZFSet ∧
        Club κ (reflecting level x.val κ) ∧
        (∀ b ∈ reflecting level x.val κ,
          Elementary x.val (level x.val b) x.val (level x.val κ.ord) ∧
          ∃ (s : level x.val b ⊆ level x.val κ.ord) (hd : level x.val b ∈ V κ),
          ∀ (m k : ℕ) (φ : language.BoundedFormula (Fin m) k)
            (v : Fin m → ↥(level x.val b)) (w : Fin k → ↥(level x.val b)),
            Holds κ (markedFormula hκ) (markedInputs hκ hg hA x hd φ v w) ↔
              @BoundedFormula.Realize language _ (structureOn x.val (level x.val κ.ord)) _ _ φ
                (inclusion s ∘ v) (inclusion s ∘ w)) ∧
        (∀ β < κ.ord, ordinalTheory κ x.val (level x.val κ.ord) β ∈ V κ ∧
          ∀ q : Query β,
            (testCode β q.asTest ∈ ordinalTheory κ x.val (level x.val κ.ord) β ↔
              q.stages level hκ hg hA x) ∧
            (q.stages level hκ hg hA x ↔ q.full κ x.val (level x.val κ.ord)) ∧
            (q.neg.stages level hκ hg hA x → ¬q.stages level hκ hg hA x)) ∧
        (∃ p, EarlyPoints level A δ κ.ord p ∧
          ∀ c, TailOver A (level A κ.ord) (p c).val (cutsOf p) (p c).val.rank) ∧
        (LevelGraph level A (level A κ.ord) → DefinableOrder A (level A κ.ord) →
          ∃ F : Selectors A (level A κ.ord), let := F.interpret
          ∃ (E : SourceExpansion skolemLanguage (level A κ.ord) A level)
            (B : Bank skolemLanguage (level A κ.ord) (δ+1).ToType) (U : B.Unary A),
            HullConclusions E B U ∧
            (∀ a i j, (pairIndex i j).toZFSet ∈ U.predImage a ↔ (e i).val ∈ (e j).val) ∧
            (∀ a (i : γ.ToType), (tag (γ * γ) i).toZFSet ∈ U.predImage a ↔ i = r) ∧
            B.hull κ.ord = level A κ.ord ∧ Club κ (jointCuts B x) ∧
            (∀ a ∈ jointCuts B x, δ < a ∧ B.hull a = level A a ∧
              A ∩ a.toZFSet = A ∧ Elementary A (level A a) A (level A κ.ord) ∧
              Elementary x.val (level x.val a) x.val (level x.val κ.ord) ∧
              TailOver A (level A κ.ord) (level A a) (jointCuts B x) a) ∧
            (∀ q : Query δ,
              (q.neg.full κ A (level A κ.ord) ↔ ¬q.full κ A (level A κ.ord)) ∧
              ∀ f : Fin q.n → Ordinal.{u}, StrictMono f → (∀ i, f i ∈ jointCuts B x) →
              ∀ v : Fin q.m → ↥(level A κ.ord), (∀ j, (v j).val = q.input f j) →
                (q.full κ A (level A κ.ord) ↔
                  @Formula.Realize language _ (structureOn A (level A κ.ord)) _ q.φ v)) ∧
            ordinalTheory κ A (level A κ.ord) δ ∈ V κ ∧ reductions E.graphs δ ∈ V κ ∧
            ∃ S : V κ, S.val = clubTheory κ A (level A κ.ord) δ ∧ S.val = testTruth B A ∧
              (∀ t : TestIndex δ, testCode δ t ∈ S.val ↔
                ∃ z ∈ ordinalTheory κ A (level A κ.ord) δ,
                  ZFSet.pair (testCode δ t) z ∈ reductions E.graphs δ) ∧
              Holds κ (allLengthsFormula hκ) (parameters hκ hδ hA S) ∧
              ∀ (a : Ordinal.{u}) (ha : a < κ.ord),
                Holds κ (stageFormula hκ) (stageEnv (parameters hκ hδ hA S)
                  ⟨_,ord_mem ha⟩ (witnesses B hκ hδ ha)) ∧
                ∀ (t : TestIndex δ) (p : Fin t.1 → a.ToType), StrictMono p →
                  (testCode δ t ∈ S.val ↔ ClubTruth κ A (level A κ.ord) t) ∧
                  (ClubTruth κ A (level A κ.ord) t ↔ Holds κ (satFormula hκ)
                    ![⟨_,small_hull B hκ hδ ha⟩,⟨_,hA⟩,⟨_,testRow_mem B hκ hδ ha t p⟩])) := by
  obtain ⟨T,hT,ht,hx,minT,γ,hg,width,e,r,D,hr,he,-,root,A,δ,hδ,hA,code,tagged,bounded,
    -,-,⟨p,early⟩,finish⟩ := IUActualIndiscernibleInternalTests H hκ good x
  refine ⟨T,hT,ht,hx,minT,γ,hg,width,e,r,D,hr,he,root,A,δ,hδ,hA,code,tagged,bounded,
    reflecting_club H hκ _,?_,?_,⟨p,early,early_tail early⟩,?_⟩
  · intro b hb
    exact ⟨reflecting_elementary H hb,marked_reflection H hκ x hg hA hT ht hx e D he r hr code hb⟩
  · intro β hβ
    refine ⟨ordinalTheory_mem _ _ hκ hβ,?_⟩
    intro q
    have read := true_stages H hκ x hg hA hT ht hx e D he r hr code hβ
    exact ⟨(ordinalTheory_read _ _ q).trans (read q),(read q).symm,
      fun hn hp => consistent H hκ _ hβ q ((read q.neg).mpr hn) ((read q).mpr hp)⟩
  · intro graph order
    obtain ⟨F,more⟩ := finish graph order
    let := F.interpret
    obtain ⟨E,B,U,laws,edges,mark,S,es,all,st⟩ := more
    have cs := es.trans (clubTheory_eq H hκ B laws).symm
    refine ⟨F,E,B,U,laws,edges,mark,full_hull B laws hκ,joint_club B laws H hκ x,?_,
      fun q => ⟨decided B laws H hκ q,uniform B laws H hκ x q⟩,
      ordinalTheory_mem _ _ hκ hδ,reductions_mem E.graphs hκ hδ,S,cs,es,?_,all,?_⟩
    · intro a ha
      refine ⟨fixed_early B laws H ha.1,fixed_hull B laws H ha.1,
        (fixed_restriction B laws H bounded ha.1).1,fixed_elementary B laws H ha.1,
        reflecting_elementary H ha.2,?_⟩
      intro n m f g hf hg cf cg
      exact fixed_tail B laws H hκ ha.1 f g hf hg
        (fun i => ⟨(cf i).1.1,(cf i).2⟩) (fun i => ⟨(cg i).1.1,(cg i).2⟩)
    · rw [cs]
      exact reduction_read H E.graphs hδ
    · intro a ha
      refine ⟨(st a ha).2.1,?_⟩
      rw [cs]
      exact fun t p hp => internal_theory H hκ B laws hδ hA t ha p hp

end
end IU.CardinalFoundation
