import IUActualRelativeTrackWidth

/-!
# Two marked ordinal tracks in a single relative predicate

Use 2 * ξ for the presentation and 2 * ξ + 1 for the marked predicate.
Left ordinal multiplication keeps even limit positions separate. The
reader computes its search bound from the interpreted predicate itself.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Inside Mark Presentation
universe u
attribute [local instance] structureOnX

namespace TwoTracks

def stripe (k : Bool) (i : Ordinal.{u}) := if k then 2*i+1 else 2*i

theorem stripe_gap {i j : Ordinal.{u}} (h : i < j) : 2*i+1 < 2*j := by
  calc
    2*i+1 < 2*i+2 := (add_lt_add_iff_left _).mpr one_lt_two
    _ = 2*(i+1) := (mul_add_one _ _).symm
    _ ≤ 2*j := mul_le_mul_right (Order.add_one_le_iff.mpr h) 2

theorem stripe_bounds (k : Bool) (i : Ordinal.{u}) :
    2*i ≤ stripe k i ∧ stripe k i ≤ 2*i+1 := by
  have h := (lt_add_one (2*i)).le
  cases k
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

theorem le_stripe (k : Bool) (i : Ordinal.{u}) : i ≤ stripe k i :=
  (Ordinal.le_mul_right i zero_lt_two).trans (stripe_bounds k i).1

theorem stripe_lt {i j : Ordinal.{u}} (h : i < j) (k : Bool) : stripe k i < 2*j :=
  (stripe_bounds k i).2.trans_lt (stripe_gap h)

theorem stripe_eq_iff {k l : Bool} {i j : Ordinal.{u}} :
    stripe k i = stripe l j ↔ k = l ∧ i = j := by
  constructor
  · intro e
    have h : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · exact False.elim (((stripe_lt h k).trans_le (stripe_bounds l j).1).ne e)
      · exact h
      · exact False.elim (((stripe_lt h l).trans_le (stripe_bounds k i).1).ne e.symm)
    subst j
    refine ⟨?_,rfl⟩
    cases k <;> cases l
    · rfl
    · exact False.elim ((lt_add_one (2*i)).ne e)
    · exact False.elim ((lt_add_one (2*i)).ne e.symm)
    · rfl
  · rintro ⟨rfl,rfl⟩
    rfl

theorem disjoint_tags (i j : Ordinal.{u}) : 2*i ≠ 2*j+1 :=
  fun e => Bool.false_ne_true (stripe_eq_iff (k := false) (l := true) (i := i) (j := j) |>.mp e).1

/-- The range is taken over precisely the ordinal members. -/
def tagged (k : Bool) (S : ZFSet.{u}) :=
  ZFSet.range fun x : ZFSet.sep ZFSet.IsOrdinal S => (stripe k x.val.rank).toZFSet

def interleave (T M : ZFSet.{u}) := tagged false T ∪ tagged true M

theorem mem_tagged {z S : ZFSet.{u}} {k : Bool} :
    z ∈ tagged k S ↔ ∃ i : Ordinal.{u}, i.toZFSet ∈ S ∧ (stripe k i).toZFSet = z := by
  rw [tagged,ZFSet.mem_range]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨hx,ho⟩ := ZFSet.mem_sep.mp x.property
    exact ⟨x.val.rank,by rwa [ho.toZFSet_rank_eq],rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨_,ZFSet.mem_sep.mpr ⟨hi,ZFSet.isOrdinal_toZFSet i⟩⟩,by rw [Ordinal.rank_toZFSet]⟩

theorem read_stripe (k : Bool) (i : Ordinal.{u}) (T M : ZFSet.{u}) :
    (stripe k i).toZFSet ∈ interleave T M ↔ i.toZFSet ∈ (if k then M else T) := by
  cases k <;> simp [interleave,mem_tagged,Ordinal.toZFSet_injective.eq_iff,stripe_eq_iff]

theorem read_even (i : Ordinal.{u}) (T M : ZFSet.{u}) :
    (2*i).toZFSet ∈ interleave T M ↔ i.toZFSet ∈ T :=
  read_stripe false i T M

theorem read_odd (i : Ordinal.{u}) (T M : ZFSet.{u}) :
    (2*i+1).toZFSet ∈ interleave T M ↔ i.toZFSet ∈ M :=
  read_stripe true i T M

variable {a γ δ : Ordinal.{u}} {A : ZFSet.{u}}
  (E : a.ToType → a.ToType → Prop) (r : a.ToType)

def pack (γ : Ordinal.{u}) (A : ZFSet.{u}) :=
  interleave (ordinalTrack E r) (marked γ A)

def coordinateBound (a γ : Ordinal.{u}) := max (tag (a*a) a) (γ+1)

def packBound (a γ : Ordinal.{u}) := 2 * coordinateBound a γ

theorem marked_bound (hA : A ⊆ γ.toZFSet) : marked γ A ⊆ (γ+1).toZFSet := by
  rw [Ordinal.toZFSet_add_one]
  intro x hx
  exact ZFSet.mem_insert_iff.mpr ((ZFSet.mem_insert_iff.mp hx).imp_right (fun h => hA h))

theorem tagged_bound (k : Bool) {S : ZFSet.{u}} (hs : S ⊆ δ.toZFSet) :
    tagged k S ⊆ (2*δ).toZFSet := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_tagged.mp hz
  exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (stripe_lt (Ordinal.toZFSet_mem_toZFSet_iff.mp (hs hi)) k)

theorem pack_subset (hA : A ⊆ γ.toZFSet) : pack E r γ A ⊆ (packBound a γ).toZFSet := by
  intro z hz
  rcases ZFSet.mem_union.mp hz with h | h
  · exact tagged_bound false (δ := coordinateBound a γ) (S := ordinalTrack E r)
      (fun _ hx => Ordinal.toZFSet_monotone (le_max_left _ _) (track_subset E r hx)) h
  · exact tagged_bound true (δ := coordinateBound a γ) (S := marked γ A)
      (fun _ hx => Ordinal.toZFSet_monotone (le_max_right _ _) (marked_bound hA hx)) h

variable {κ : Cardinal.{u}}

theorem double_lt (hκ : κ.IsInaccessible) (h : δ < κ.ord) : 2*δ < κ.ord := by
  rw [Cardinal.lt_ord,Ordinal.card_mul,Ordinal.card_ofNat]
  exact Cardinal.mul_lt_of_lt hκ.aleph0_lt.le (hκ.nat_lt 2) (Cardinal.lt_ord.mp h)

theorem coordinateBound_lt (hκ : κ.IsInaccessible) (ha : a < κ.ord) (hγ : γ < κ.ord) :
    coordinateBound a γ < κ.ord :=
  max_lt (track_bound hκ ha) ((Cardinal.isSuccLimit_ord hκ.aleph0_lt.le).add_one_lt hγ)

theorem packBound_lt (hκ : κ.IsInaccessible) (ha : a < κ.ord) (hγ : γ < κ.ord) :
    packBound a γ < κ.ord :=
  double_lt hκ (coordinateBound_lt hκ ha hγ)

/-- Install the actual packed predicate with its proved ordinal support. -/
def world {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} (H : LevelObservation level)
    (hκ : κ.IsInaccessible) (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
    (ha : a < κ.ord) (hγ : γ < κ.ord) (hA : A ⊆ γ.toZFSet) : World.{u} :=
  ⟨level,pack E r γ A,κ,packBound a γ,H,hκ,good,pack_subset E r hA,packBound_lt hκ ha hγ⟩

/-- A search domain computed solely from the code. The successor includes
an index which equals the union of all tagged ordinals. -/
def searchBound (B : ZFSet.{u}) :=
  insert (ZFSet.sUnion B) (ZFSet.sUnion B)

def setTag (k : Bool) (x : ZFSet.{u}) :=
  let even := addressOp (· * ·) (numeral 2) x
  if k then addressOp (· + ·) even (numeral 1) else even

theorem setTag_ord (k : Bool) (i : Ordinal.{u}) :
    setTag k i.toZFSet = (stripe k i).toZFSet := by
  cases k <;> simp [setTag,numeral,addressOp_ord,stripe]

def selectTrack (k : Bool) (B : ZFSet.{u}) :=
  ZFSet.sep (fun x => x.IsOrdinal ∧ setTag k x ∈ B) (searchBound B)

variable {B : ZFSet.{u}}

theorem union_ordinal (hb : ∀ y ∈ B, y.IsOrdinal) : (ZFSet.sUnion B).IsOrdinal := by
  refine ZFSet.isOrdinal_iff_forall_mem_isOrdinal.mpr
    ⟨ZFSet.IsTransitive.sUnion' (fun y hy => (hb y hy).isTransitive),?_⟩
  intro x hx
  obtain ⟨y,hy,h⟩ := ZFSet.mem_sUnion.mp hx
  exact (hb y hy).mem h

theorem bound_ordinal (hb : ∀ y ∈ B, y.IsOrdinal) : (searchBound B).IsOrdinal :=
  ZFSet.isOrdinal_succ (union_ordinal hb)

theorem covers (hb : ∀ y ∈ B, y.IsOrdinal) {i : Ordinal.{u}} {k : Bool}
    (h : (stripe k i).toZFSet ∈ B) : i.toZFSet ∈ searchBound B := by
  have sub : i.toZFSet ⊆ ZFSet.sUnion B := fun _ hx =>
    ZFSet.mem_sUnion_of_mem (Ordinal.toZFSet_monotone (le_stripe k i) hx) h
  exact ZFSet.mem_insert_iff.mpr
    (((ZFSet.isOrdinal_toZFSet i).subset_iff_eq_or_mem (union_ordinal hb)).mp sub)

theorem selectTrack_ord (hb : ∀ y ∈ B, y.IsOrdinal) (k : Bool) (i : Ordinal.{u}) :
    i.toZFSet ∈ selectTrack k B ↔ (stripe k i).toZFSet ∈ B := by
  rw [selectTrack,ZFSet.mem_sep,setTag_ord]
  exact ⟨fun h => h.2.2,fun h => ⟨covers hb h,ZFSet.isOrdinal_toZFSet i,h⟩⟩

theorem interleave_ordinals (T M : ZFSet.{u}) : ∀ z ∈ interleave T M, z.IsOrdinal := by
  intro z hz
  rcases ZFSet.mem_union.mp hz with h | h <;>
    obtain ⟨i,_,rfl⟩ := mem_tagged.mp h <;> exact ZFSet.isOrdinal_toZFSet _

theorem recover_track (k : Bool) (T M : ZFSet.{u})
    (hs : (if k then M else T) ⊆ δ.toZFSet) :
    selectTrack k (interleave T M) = (if k then M else T) := by
  apply ZFSet.ext
  intro x
  have test (ho : x.IsOrdinal) :
      x ∈ selectTrack k (interleave T M) ↔ x ∈ (if k then M else T) := by
    have h := (selectTrack_ord (interleave_ordinals T M) k x.rank).trans
      (read_stripe k x.rank T M)
    rwa [ho.toZFSet_rank_eq] at h
  exact ⟨fun h => (test (ZFSet.mem_sep.mp h).2.1).mp h,
    fun h => (test ((ZFSet.isOrdinal_toZFSet δ).mem (hs h))).mpr h⟩

theorem recover_even (γ : Ordinal.{u}) (A : ZFSet.{u}) :
    selectTrack false (pack E r γ A) = ordinalTrack E r :=
  recover_track false (ordinalTrack E r) (marked γ A) (track_subset E r)

theorem recover_odd (hA : A ⊆ γ.toZFSet) :
    selectTrack true (pack E r γ A) = marked γ A :=
  recover_track true (ordinalTrack E r) (marked γ A) (marked_bound hA)

end TwoTracks

open TwoTracks

namespace DF
variable {I : Type} {f : Fn.{u} I}

theorem unionMembers (hf : DF f) :
    DF (I := I) (fun W v => ZFSet.sUnion (f W v)) := by
  apply DF.ext (fun W v => W.big (hf.1 W v))
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  have y := DF.var.{u} (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inr 0)
  apply ((y.mem hf.up.up).and (x.up.mem y)).ex.congr
  intro W v
  rw [ZFSet.mem_sUnion]
  exact ⟨fun ⟨z,hz,h⟩ => ⟨z.val,hz,h⟩,fun ⟨z,hz,h⟩ =>
    ⟨⟨z,W.tr.mem_trans hz (hf.1 W _)⟩,hz,h⟩⟩

theorem searchBound (hf : DF f) :
    DF (I := I) (fun W v => TwoTracks.searchBound (f W v)) :=
  hf.unionMembers.ins hf.unionMembers

theorem setTag (k : Bool) (hf : DF f) :
    DF (I := I) (fun W v => TwoTracks.setTag k (f W v)) := by
  have even := (DF.num 2).addressMul hf
  cases k
  · exact even
  · exact even.addressSum (DF.num 1)

end DF

theorem DP.stripeTest (k : Bool) {I : Type} {f g : Fn.{u} I} (hf : DF f) (hg : DF g) :
    DP (I := I) (fun W v => (f W v).IsOrdinal ∧ setTag k (f W v) ∈ g W v) :=
  (DP.ordinal hf).and ((DF.setTag k hf).mem hg)

/-- Variables are the candidate original position and the packed set. -/
def stripeTestFormula (k : Bool) : language.Formula (Fin 2) :=
  (DP.stripeTest k (DF.var.{u} 0) (DF.var 1)).choose

namespace World
variable (W : World.{u})

theorem realize_stripeTest (k : Bool) (x b : W.X) :
    (stripeTestFormula.{u} k).Realize (Fin.cons x ![b]) ↔
      x.val.IsOrdinal ∧ setTag k x.val ∈ b.val :=
  (DP.stripeTest k (DF.var.{u} (I := Fin 2) 0) (DF.var 1)).choose_spec W (Fin.cons x ![b])

theorem searchBound_mem (b : W.X) : searchBound b.val ∈ W.X :=
  W.ins (W.big b.property) (W.big b.property)

/-- The actual predicate is available by W.pred. Its internal search
domain is a genuine ordinal below the ambient initial ordinal. -/
theorem predicate_searchBound :
    searchBound W.A ∈ W.X ∧ (searchBound W.A).IsOrdinal ∧ (searchBound W.A).rank < W.κ.ord := by
  have h := W.searchBound_mem ⟨_,W.pred⟩
  have ho : (searchBound W.A).IsOrdinal :=
    bound_ordinal (fun _ hy => (ZFSet.isOrdinal_toZFSet W.γ).mem (W.bound hy))
  exact ⟨h,ho,W.rank_lt ⟨_,h⟩ ho⟩

/-- Select one coordinate by Separation over the internal search domain.
The only set parameter is the packed predicate itself. -/
theorem selectTrack_mem (k : Bool) (b : W.X) : selectTrack k b.val ∈ W.X := by
  have hd := W.searchBound_mem b
  obtain ⟨s,hs⟩ := W.H.separation W.inc W.good W.bound W.small
    ⟨_,hd⟩ (m := 1) ![b] (stripeTestFormula.{u} k)
  have test (x : W.X) : x.val ∈ s.val ↔ x.val ∈ selectTrack k b.val := by
    rw [selectTrack,ZFSet.mem_sep]
    exact (hs x).trans (and_congr_right fun _ => W.realize_stripeTest k x b)
  have h : s.val = selectTrack k b.val := by
    apply ZFSet.ext
    intro x
    exact ⟨fun hx => (test ⟨_,W.tr.mem_trans hx s.property⟩).mp hx,
      fun hx => (test ⟨_,W.tr.mem_trans (ZFSet.mem_sep.mp hx).1 hd⟩).mpr hx⟩
  exact h ▸ s.property

end World

theorem DF.selectTrack {I : Type} {f : Fn.{u} I} (k : Bool) (hf : DF f) :
    DF (I := I) (fun W v => TwoTracks.selectTrack k (f W v)) := by
  apply DF.ext (fun W v => W.selectTrack_mem k ⟨_,hf.1 W v⟩)
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  apply ((x.mem hf.searchBound.up).and (DP.stripeTest k x hf.up)).congr
  intro W v
  rw [TwoTracks.selectTrack,ZFSet.mem_sep]

/-- The sole argument is the search bound of the interpreted predicate. -/
def searchBoundFormula : language.Formula (Fin 1) :=
  ((DF.var.{u} 0).eq DF.pred.searchBound).choose

/-- Both original tracks as outputs. The predicate is interpreted by W.A. -/
def splitTracksFormula : language.Formula (Fin 2) :=
  let q (i : Fin 2) := DF.var.{u} i
  (((q 0).eq (DF.selectTrack false DF.pred)).and
    ((q 1).eq (DF.selectTrack true DF.pred))).choose

/-- Variables are marked track, greatest member and unmarked remainder. -/
def markedTrackFormula : language.Formula (Fin 3) :=
  let q (i : Fin 3) := DF.var.{u} i
  ((DP.trackGreatest (q 0) (q 1)).and ((q 2).eq ((q 0).dropPoint (q 1)))).choose

/-- The only free variables are the five outputs in order
width, relation, root, predicate bound, unmarked predicate.
The presentation and marked predicate are quantified inside X. -/
def twoTracksFormula : language.Formula (Fin 5) :=
  let split : Fin 2 → Fin 5 ⊕ Fin 2 := ![.inr 0,.inr 1]
  let width : Fin 2 → Fin 5 ⊕ Fin 2 := ![.inr 0,.inl 0]
  let read : Fin 3 → Fin 5 ⊕ Fin 2 := ![.inr 0,.inl 1,.inl 2]
  let unpack : Fin 3 → Fin 5 ⊕ Fin 2 := ![.inr 1,.inl 3,.inl 4]
  (splitTracksFormula.{u}.relabel split ⊓ (trackWidthFormula.{u}.relabel width ⊓
    (singleTrackFormula.{u}.relabel read ⊓ markedTrackFormula.{u}.relabel unpack))).iExs (Fin 2)

namespace World
variable (W : World.{u})

theorem searchBoundFormula_iff (d : W.X) :
    searchBoundFormula.{u}.Realize ![d] ↔ d.val = searchBound W.A :=
  ((DF.var.{u} (I := Fin 1) 0).eq DF.pred.searchBound).choose_spec W ![d]

theorem unique_searchBound : ∃! d : W.X, searchBoundFormula.{u}.Realize ![d] :=
  ⟨⟨_,W.predicate_searchBound.1⟩,(W.searchBoundFormula_iff _).mpr rfl,
    fun d h => Subtype.ext ((W.searchBoundFormula_iff d).mp h)⟩

theorem realize_splitTracks (t m : W.X) :
    splitTracksFormula.{u}.Realize ![t,m] ↔
      t.val = selectTrack false W.A ∧ m.val = selectTrack true W.A := by
  have q (i : Fin 2) := DF.var.{u} i
  exact (((q 0).eq (DF.selectTrack false DF.pred)).and
    ((q 1).eq (DF.selectTrack true DF.pred))).choose_spec W ![t,m]

theorem realize_markedTrack (m g p : W.X) :
    markedTrackFormula.{u}.Realize ![m,g,p] ↔
      W.trackGreatest m.val g.val ∧ p.val = m.val \ {g.val} := by
  have q (i : Fin 3) := DF.var.{u} i
  exact ((DP.trackGreatest (q 0) (q 1)).and
    ((q 2).eq ((q 0).dropPoint (q 1)))).choose_spec W ![m,g,p]

theorem realize_twoTracks (v : Fin 5 → ↥W.X) :
    twoTracksFormula.{u}.Realize v ↔
      ∃ t m : W.X, splitTracksFormula.{u}.Realize ![t,m] ∧
        trackWidthFormula.{u}.Realize ![t,v 0] ∧
        singleTrackFormula.{u}.Realize ![t,v 1,v 2] ∧
        markedTrackFormula.{u}.Realize ![m,v 3,v 4] := by
  have two (b : Fin 2 → ↥W.X) : b = ![b 0,b 1] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rw [Fin.eq_zero j]; rfl
  have three (b : Fin 3 → ↥W.X) : b = ![b 0,b 1,b 2] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => rw [Fin.eq_zero j]; rfl
  rw [twoTracksFormula,Formula.realize_iExs]
  simp only [Formula.realize_inf,Formula.realize_relabel]
  have step (b : Fin 2 → ↥W.X) :
      splitTracksFormula.{u}.Realize (Sum.elim v b ∘ ![.inr 0,.inr 1]) ∧
        trackWidthFormula.{u}.Realize (Sum.elim v b ∘ ![.inr 0,.inl 0]) ∧
        singleTrackFormula.{u}.Realize (Sum.elim v b ∘ ![.inr 0,.inl 1,.inl 2]) ∧
        markedTrackFormula.{u}.Realize (Sum.elim v b ∘ ![.inr 1,.inl 3,.inl 4]) ↔
      splitTracksFormula.{u}.Realize ![b 0,b 1] ∧
        trackWidthFormula.{u}.Realize ![b 0,v 0] ∧
        singleTrackFormula.{u}.Realize ![b 0,v 1,v 2] ∧
        markedTrackFormula.{u}.Realize ![b 1,v 3,v 4] :=
    and_congr (iff_of_eq (congrArg (fun x => splitTracksFormula.{u}.Realize x) (two _)))
      (and_congr (iff_of_eq (congrArg (fun x => trackWidthFormula.{u}.Realize x) (two _)))
        (and_congr (iff_of_eq (congrArg (fun x => singleTrackFormula.{u}.Realize x) (three _)))
          (iff_of_eq (congrArg (fun x => markedTrackFormula.{u}.Realize x) (three _)))))
  exact ⟨fun ⟨b,h⟩ => ⟨b 0,b 1,(step b).mp h⟩,fun ⟨t,m,h⟩ => ⟨![t,m],(step _).mpr h⟩⟩

variable {a γ : Ordinal.{u}} {A : ZFSet.{u}} (E : a.ToType → a.ToType → Prop) (r : a.ToType)

theorem markedTrackFormula_iff (hA : A ⊆ γ.toZFSet) {m : W.X} (hm : m.val = marked γ A)
    (g p : W.X) :
    markedTrackFormula.{u}.Realize ![m,g,p] ↔ g.val = γ.toZFSet ∧ p.val = A := by
  rw [W.realize_markedTrack,W.trackGreatest_iff m.property,hm,maximum_iff hA]
  apply and_congr_right
  intro e
  rw [e,recover hA]

theorem marked_outputs_mem (hA : A ⊆ γ.toZFSet) (hm : marked γ A ∈ W.X) :
    γ.toZFSet ∈ W.X ∧ A ∈ W.X ∧ γ < W.κ.ord := by
  have hg : γ.toZFSet ∈ W.X := W.tr.mem_trans (ZFSet.mem_insert _ _) hm
  have hp := W.drop_mem ⟨_,hm⟩ ⟨_,hg⟩
  change marked γ A \ {γ.toZFSet} ∈ W.X at hp
  rw [recover hA] at hp
  exact ⟨hg,hp,(W.H.toZFSet_mem_iff W.A).mp hg⟩

/-- Neither separated track is an input. -/
theorem splitTracks_mem (hA : A ⊆ γ.toZFSet) (hB : W.A = pack E r γ A) :
    ordinalTrack E r ∈ W.X ∧ marked γ A ∈ W.X := by
  have even : selectTrack false W.A ∈ W.X := W.selectTrack_mem false ⟨_,W.pred⟩
  have odd : selectTrack true W.A ∈ W.X := W.selectTrack_mem true ⟨_,W.pred⟩
  rw [hB,recover_even] at even
  rw [hB,recover_odd E r hA] at odd
  exact ⟨even,odd⟩

theorem searchBound_covers (hA : A ⊆ γ.toZFSet) (hB : W.A = pack E r γ A) :
    ordinalTrack E r ⊆ searchBound W.A ∧ marked γ A ⊆ searchBound W.A := by
  rw [hB]
  constructor
  · intro z hz
    have h : z ∈ selectTrack false (pack E r γ A) := by rwa [recover_even]
    exact ZFSet.sep_subset h
  · intro z hz
    have h : z ∈ selectTrack true (pack E r γ A) := by rwa [recover_odd E r hA]
    exact ZFSet.sep_subset h

theorem splitTracksFormula_iff (hA : A ⊆ γ.toZFSet) (hB : W.A = pack E r γ A) (t m : W.X) :
    splitTracksFormula.{u}.Realize ![t,m] ↔ t.val = ordinalTrack E r ∧ m.val = marked γ A := by
  rw [W.realize_splitTracks,hB,recover_even,recover_odd E r hA]

theorem unique_splitTracks (hA : A ⊆ γ.toZFSet) (hB : W.A = pack E r γ A) :
    ∃! b : ↥W.X × ↥W.X, splitTracksFormula.{u}.Realize ![b.1,b.2] := by
  obtain ⟨ht,hm⟩ := W.splitTracks_mem E r hA hB
  refine ⟨(⟨_,ht⟩,⟨_,hm⟩),(W.splitTracksFormula_iff E r hA hB _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro p hp
  have h := (W.splitTracksFormula_iff E r hA hB p.1 p.2).mp hp
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

/-- The five original objects and their ordinal bounds follow from the
two genuine separated tracks. The marker is removed inside the same X. -/
theorem twoTracks_outputs_mem (hA : A ⊆ γ.toZFSet) (hB : W.A = pack E r γ A) :
    a < W.κ.ord ∧ γ < W.κ.ord ∧ a.toZFSet ∈ W.X ∧ ordRelation E ∈ W.X ∧
    (r : Ordinal).toZFSet ∈ W.X ∧ γ.toZFSet ∈ W.X ∧ A ∈ W.X := by
  obtain ⟨ht,hm⟩ := W.splitTracks_mem E r hA hB
  obtain ⟨ha,hw,hd,hi,_⟩ := W.read_singleTrack E r (t := ⟨_,ht⟩) rfl
  obtain ⟨hg,hp,hγ⟩ := W.marked_outputs_mem hA hm
  exact ⟨ha,hγ,hw,hd,hi,hg,hp⟩

theorem twoTracksFormula_iff (hA : A ⊆ γ.toZFSet) (hB : W.A = pack E r γ A)
    (v : Fin 5 → ↥W.X) :
    twoTracksFormula.{u}.Realize v ↔
      (v 0).val = a.toZFSet ∧ (v 1).val = ordRelation E ∧ (v 2).val = (r : Ordinal).toZFSet ∧
      (v 3).val = γ.toZFSet ∧ (v 4).val = A := by
  rw [W.realize_twoTracks]
  have read (t m : W.X) (h : splitTracksFormula.{u}.Realize ![t,m]) :
      trackWidthFormula.{u}.Realize ![t,v 0] ∧
        singleTrackFormula.{u}.Realize ![t,v 1,v 2] ∧
        markedTrackFormula.{u}.Realize ![m,v 3,v 4] ↔
      (v 0).val = a.toZFSet ∧ (v 1).val = ordRelation E ∧ (v 2).val = (r : Ordinal).toZFSet ∧
        (v 3).val = γ.toZFSet ∧ (v 4).val = A := by
    obtain ⟨ht,hm⟩ := (W.splitTracksFormula_iff E r hA hB t m).mp h
    obtain ⟨_,_,_,_,_,hw,hs,_⟩ := W.read_singleTrack E r ht
    rw [hw,hs,W.markedTrackFormula_iff hA hm,and_assoc]
  constructor
  · rintro ⟨t,m,h,rest⟩
    exact (read t m h).mp rest
  · intro h
    obtain ⟨⟨t,m⟩,ht,_⟩ := W.unique_splitTracks E r hA hB
    exact ⟨t,m,ht,(read t m ht).mpr h⟩

theorem unique_twoTracks (hA : A ⊆ γ.toZFSet) (hB : W.A = pack E r γ A) :
    ∃! v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v := by
  obtain ⟨_,_,hw,hd,hi,hg,hp⟩ := W.twoTracks_outputs_mem E r hA hB
  let v : Fin 5 → ↥W.X := ![⟨_,hw⟩,⟨_,hd⟩,⟨_,hi⟩,⟨_,hg⟩,⟨_,hp⟩]
  refine ⟨v,(W.twoTracksFormula_iff E r hA hB v).mpr ⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  intro w h
  obtain ⟨h0,h1,h2,h3,h4⟩ := (W.twoTracksFormula_iff E r hA hB w).mp h
  funext j
  cases j using Fin.cases with
  | zero => exact Subtype.ext h0
  | succ j =>
    cases j using Fin.cases with
    | zero => exact Subtype.ext h1
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Subtype.ext h2
      | succ j =>
        cases j using Fin.cases with
        | zero => exact Subtype.ext h3
        | succ j => rw [Fin.eq_zero j]; exact Subtype.ext h4

/-- The second track contains the delimiter even for the empty predicate
with bound zero. Its only odd address in that case is one. -/
theorem zero_marked_track (hB : W.A = pack E r 0 ∅) :
    (∀ i : Ordinal.{u}, (2*i+1).toZFSet ∈ W.A ↔ i = 0) ∧
    (1 : Ordinal.{u}).toZFSet ∈ W.A ∧
    (∀ v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v ↔
      (v 0).val = a.toZFSet ∧ (v 1).val = ordRelation E ∧
      (v 2).val = (r : Ordinal).toZFSet ∧ (v 3).val = ∅ ∧ (v 4).val = ∅) ∧
    ∃! v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v := by
  have hb : (∅ : ZFSet.{u}) ⊆ (0 : Ordinal.{u}).toZFSet :=
    fun _ h => (ZFSet.notMem_empty _ h).elim
  have odd (i : Ordinal.{u}) : (2*i+1).toZFSet ∈ W.A ↔ i = 0 := by
    rw [hB,pack,read_odd,marked,ZFSet.mem_insert_iff]
    exact (or_iff_left (ZFSet.notMem_empty _)).trans Ordinal.toZFSet_injective.eq_iff
  refine ⟨odd,?_,?_,W.unique_twoTracks E r hb hB⟩
  · simpa only [mul_zero,zero_add] using (odd 0).mpr rfl
  · intro v
    rw [W.twoTracksFormula_iff E r hb hB v,Ordinal.toZFSet_zero]

/-- At width one the distinguished position is zero. The odd marker and
the actual predicate are unaffected by the edge bit. -/
theorem one_width_tracks
    (D : (1 : Ordinal.{u}).ToType → (1 : Ordinal.{u}).ToType → Prop)
    (j : (1 : Ordinal.{u}).ToType) (hA : A ⊆ γ.toZFSet) (hB : W.A = pack D j γ A) :
    (∀ v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v ↔
      (v 0).val = (1 : Ordinal.{u}).toZFSet ∧ (v 1).val = ordRelation D ∧ (v 2).val = ∅ ∧
      (v 3).val = γ.toZFSet ∧ (v 4).val = A) ∧
    ∃! v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v := by
  have hj : (j : Ordinal) = 0 := Order.lt_one_iff.mp j.toOrd.property
  refine ⟨?_,W.unique_twoTracks D j hA hB⟩
  intro v
  rw [W.twoTracksFormula_iff D j hA hB v,hj,Ordinal.toZFSet_zero]

end World

/-- Even before using the packing hypothesis, the guarded width reader
rejects a proposed empty domain. -/
theorem World.twoTracks_positive (W : World.{u}) (v : Fin 5 → ↥W.X)
    (h : twoTracksFormula.{u}.Realize v) : (v 0).val ≠ ∅ := by
  obtain ⟨t,_,_,hw,_⟩ := (W.realize_twoTracks v).mp h
  exact ((W.realize_trackWidth t (v 0)).mp hw).1

namespace TwoTracks
variable {a γ : Ordinal.{u}} {A : ZFSet.{u}} {κ : Cardinal.{u}}
  (E : a.ToType → a.ToType → Prop) (r : a.ToType)

/-- Bounds for all original positions, their two tags and the packed set. -/
theorem bounded_pack (hκ : κ.IsInaccessible) (ha : a < κ.ord) (hγ : γ < κ.ord)
    (hA : A ⊆ γ.toZFSet) :
    let c := coordinateBound a γ
    let b := packBound a γ
    ordinalTrack E r ⊆ c.toZFSet ∧ marked γ A ⊆ c.toZFSet ∧ c < κ.ord ∧
    (∀ i < c, i ≤ 2*i ∧ 2*i < 2*i+1 ∧ 2*i+1 < b) ∧
    pack E r γ A ⊆ b.toZFSet ∧ b < κ.ord := by
  exact ⟨fun _ h => Ordinal.toZFSet_monotone (le_max_left _ _) (track_subset E r h),
    fun _ h => Ordinal.toZFSet_monotone (le_max_right _ _) (marked_bound hA h),
    coordinateBound_lt hκ ha hγ,fun i hi =>
      ⟨Ordinal.le_mul_right i zero_lt_two,lt_add_one _,stripe_gap hi⟩,
    pack_subset E r hA,packBound_lt hκ ha hγ⟩

/-- Instantiate the original hierarchy with B itself. Neither track nor
any of the five outputs is assumed to be a member of the relative level. -/
theorem read_twoTracks {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}} (H : LevelObservation level)
    (hκ : κ.IsInaccessible) (good : ∀ D ⊆ κ.ord.toZFSet, Good level D κ.ord)
    (ha : a < κ.ord) (hγ : γ < κ.ord) (hA : A ⊆ γ.toZFSet) :
    let B := pack E r γ A
    let X := level B κ.ord
    letI := structureOn B X
    B ⊆ (packBound a γ).toZFSet ∧ packBound a γ < κ.ord ∧ B ∈ X ∧
    searchBound B ∈ X ∧ (searchBound B).IsOrdinal ∧ (searchBound B).rank < κ.ord ∧
    ordinalTrack E r ⊆ searchBound B ∧ marked γ A ⊆ searchBound B ∧
    ordinalTrack E r ∈ X ∧ marked γ A ∈ X ∧
    a.toZFSet ∈ X ∧ ordRelation E ∈ X ∧ (r : Ordinal).toZFSet ∈ X ∧ γ.toZFSet ∈ X ∧ A ∈ X ∧
    (∀ t m : X, splitTracksFormula.{u}.Realize ![t,m] ↔
      t.val = ordinalTrack E r ∧ m.val = marked γ A) ∧
    (∀ v : Fin 5 → ↥X, twoTracksFormula.{u}.Realize v ↔
      (v 0).val = a.toZFSet ∧ (v 1).val = ordRelation E ∧ (v 2).val = (r : Ordinal).toZFSet ∧
      (v 3).val = γ.toZFSet ∧ (v 4).val = A) ∧
    ∃! v : Fin 5 → ↥X, twoTracksFormula.{u}.Realize v := by
  let W := world E r H hκ good ha hγ hA
  have hB : W.A = pack E r γ A := rfl
  obtain ⟨hd,ho,hr⟩ := W.predicate_searchBound
  obtain ⟨ht,hm⟩ := W.splitTracks_mem E r hA hB
  obtain ⟨st,sm⟩ := W.searchBound_covers E r hA hB
  obtain ⟨_,_,hw,he,hi,hg,hp⟩ := W.twoTracks_outputs_mem E r hA hB
  exact ⟨W.bound,W.small,W.pred,hd,ho,hr,st,sm,ht,hm,hw,he,hi,hg,hp,
    W.splitTracksFormula_iff E r hA hB,W.twoTracksFormula_iff E r hA hB,
    W.unique_twoTracks E r hA hB⟩

end TwoTracks
end IU.CardinalFoundation.Relative.Internal
