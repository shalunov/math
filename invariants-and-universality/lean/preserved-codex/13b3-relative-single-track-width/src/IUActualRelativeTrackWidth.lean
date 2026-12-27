import IUActualRelativeAddressTrack

/-!
# Recovering the width of a single marked ordinal track

The two greatest members are computed in the original relative level.
The second is the square of the width. The final reader binds the width
internally and leaves the track and two outputs as its only free variables.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Inside Mark Presentation
universe u
attribute [local instance] structureOnX

theorem trackSquare_strictMono : StrictMono (fun a : Ordinal.{u} => a * a) :=
  fun a _ h => (mul_le_mul_left h.le a).trans_lt
    (mul_lt_mul_of_pos_left h (bot_le.trans_lt h))

theorem track_positive {a : Ordinal.{u}} (r : a.ToType) : 0 < a :=
  bot_le.trans_lt r.toOrd.property

theorem no_zero_track (t : ZFSet.{u}) :
    ¬ ∃ (E : (0 : Ordinal.{u}).ToType → (0 : Ordinal.{u}).ToType → Prop)
      (r : (0 : Ordinal.{u}).ToType), t = ordinalTrack E r := by
  rintro ⟨_,r,_⟩
  exact (lt_irrefl _) (track_positive r)

namespace World
variable (W : World.{u})

/-- Literal removal of a member, by Separation in X. -/
theorem drop_mem (t u : W.X) : t.val \ {u.val} ∈ W.X := by
  obtain ⟨φ,hφ⟩ := ((DF.var.{u} (I := Fin 2) 0).eq (DF.var 1)).neg
  obtain ⟨s,hs⟩ := W.H.separation W.inc W.good W.bound W.small t (m := 1) ![u] φ
  have test (z : W.X) : z.val ∈ s.val ↔ z.val ∈ t.val \ {u.val} := by
    have e : φ.Realize (Fin.cons z ![u]) ↔ z.val ≠ u.val := hφ W (Fin.cons z ![u])
    rw [ZFSet.mem_sdiff,ZFSet.mem_singleton]
    exact (hs z).trans (and_congr_right fun _ => e)
  have h : s.val = t.val \ {u.val} := by
    apply ZFSet.ext
    intro z
    exact ⟨fun hz => (test ⟨_,W.tr.mem_trans hz s.property⟩).mp hz,fun hz =>
      (test ⟨_,W.tr.mem_trans (ZFSet.mem_sdiff.mp hz).1 t.property⟩).mpr hz⟩
  exact h ▸ s.property

def trackGreatest (t z : ZFSet.{u}) : Prop :=
  z ∈ t ∧ ∀ x : W.X, x.val ∈ t → x.val ∈ z ∨ x.val = z

def trackMarkers (t u v : ZFSet.{u}) : Prop :=
  W.trackGreatest t u ∧ W.trackGreatest (t \ {u}) v

theorem trackGreatest_iff {t : ZFSet.{u}} (ht : t ∈ W.X) (z : ZFSet.{u}) :
    W.trackGreatest t z ↔ z ∈ t ∧ ∀ x ∈ t, x ∈ z ∨ x = z :=
  and_congr_right fun _ =>
    ⟨fun h x hx => h ⟨x,W.tr.mem_trans hx ht⟩ hx, fun h x => h x.val⟩

end World

theorem DF.dropPoint {I : Type} {f g : Fn.{u} I} (hf : DF f) (hg : DF g) :
    DF (I := I) (fun W v => f W v \ {g W v}) := by
  apply DF.ext (fun W v => W.drop_mem ⟨_,hf.1 W v⟩ ⟨_,hg.1 W v⟩)
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  apply ((x.mem hf.up).and (x.eq hg.up).neg).congr
  intro W v
  rw [ZFSet.mem_sdiff,ZFSet.mem_singleton]

theorem DP.trackGreatest {I : Type} {f g : Fn.{u} I} (hf : DF f) (hg : DF g) :
    DP (I := I) (fun W v => W.trackGreatest (f W v) (g W v)) := by
  have x := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (hg.mem hf).and (((x.mem hf.up).imp ((x.mem hg.up).or (x.eq hg.up))).all)

theorem DP.trackMarkers {I : Type} {f g h : Fn.{u} I} (hf : DF f) (hg : DF g) (hh : DF h) :
    DP (I := I) (fun W v => W.trackMarkers (f W v) (g W v) (h W v)) :=
  (DP.trackGreatest hf hg).and (DP.trackGreatest (hf.dropPoint hg) hh)

/-- The variables are the track, its greatest member and its second greatest member. -/
def trackMarkersFormula : language.Formula (Fin 3) :=
  (DP.trackMarkers (DF.var.{u} 0) (DF.var 1) (DF.var 2)).choose

namespace World
variable (W : World.{u}) {a : Ordinal.{u}} (E : a.ToType → a.ToType → Prop)
  (r : a.ToType) {t : W.X}

theorem realize_trackMarkers (s u v : W.X) :
    trackMarkersFormula.{u}.Realize ![s,u,v] ↔ W.trackMarkers s.val u.val v.val :=
  (DP.trackMarkers (DF.var.{u} (I := Fin 3) 0) (DF.var 1) (DF.var 2)).choose_spec W ![s,u,v]

theorem greatest_track_iff (ht : t.val = ordinalTrack E r) (z : ZFSet.{u}) :
    W.trackGreatest t.val z ↔ z = (tag (a*a) r).toZFSet := by
  rw [W.trackGreatest_iff t.property,ht]
  exact maximum_iff (inner_subset (show edges E ⊆ (a*a).toZFSet from ZFSet.sep_subset) r) z

theorem drop_track (ht : t.val = ordinalTrack E r) :
    t.val \ {(tag (a*a) r).toZFSet} = marked (a*a) (edges E) := by
  rw [ht]
  exact recover (inner_subset (show edges E ⊆ (a*a).toZFSet from ZFSet.sep_subset) r)

theorem second_track_iff (ht : t.val = ordinalTrack E r) (z : ZFSet.{u}) :
    W.trackGreatest (t.val \ {(tag (a*a) r).toZFSet}) z ↔ z = (a*a).toZFSet := by
  have hu := ((W.greatest_track_iff E r ht _).mpr rfl).1
  rw [W.trackGreatest_iff (W.drop_mem t ⟨_,W.tr.mem_trans hu t.property⟩),W.drop_track E r ht]
  exact maximum_iff (show edges E ⊆ (a*a).toZFSet from ZFSet.sep_subset) z

theorem trackMarkersFormula_iff (ht : t.val = ordinalTrack E r) (u v : W.X) :
    trackMarkersFormula.{u}.Realize ![t,u,v] ↔
      u.val = (tag (a*a) r).toZFSet ∧ v.val = (a*a).toZFSet := by
  rw [W.realize_trackMarkers,trackMarkers,W.greatest_track_iff E r ht]
  apply and_congr_right
  intro e
  rw [e,W.second_track_iff E r ht]

theorem track_markers_present (ht : t.val = ordinalTrack E r) :
    (tag (a*a) r).toZFSet ∈ t.val ∧ (a*a).toZFSet ∈ t.val ∧
    (a*a).toZFSet ∈ (tag (a*a) r).toZFSet ∧ (a*a).toZFSet ≠ (tag (a*a) r).toZFSet := by
  have h := ((W.second_track_iff E r ht _).mpr rfl).1
  rw [ZFSet.mem_sdiff,ZFSet.mem_singleton] at h
  exact ⟨((W.greatest_track_iff E r ht _).mpr rfl).1,h.1,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_tag _ _),h.2⟩

theorem unique_trackMarkers (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) :
    ∃! p : ↥W.X × ↥W.X, trackMarkersFormula.{u}.Realize ![t,p.1,p.2] := by
  refine ⟨(⟨_,W.index_mem (W.root_cut_lt ha r)⟩,⟨_,W.product_mem ha ha⟩),
    (W.trackMarkersFormula_iff E r ht _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro p hp
  have h := (W.trackMarkersFormula_iff E r ht p.1 p.2).mp hp
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

end World

/-- Variables are t and w. Require a nonempty width and bind both markers
inside the relative level. The square test itself guards ordinality. -/
def trackWidthFormula : language.Formula (Fin 2) :=
  let top : Fin 3 → Fin 2 ⊕ Fin 2 := ![.inl 0,.inr 0,.inr 1]
  let sq : Fin 3 → Fin 2 ⊕ Fin 2 := ![.inr 1,.inl 1,.inl 1]
  ((DF.var.{u} (I := Fin 2) 1).eq DF.zero).neg.choose ⊓
    ((trackMarkersFormula.{u}.relabel top ⊓ mulFormula.{u}.relabel sq).iExs (Fin 2))

/-- Bind the recovered width in the previously checked four-variable reader.
The remaining arguments are the single track, the relation and the root. -/
def singleTrackFormula : language.Formula (Fin 3) :=
  let recoverWidth : Fin 2 → Fin 3 ⊕ Fin 1 := ![.inl 0,.inr 0]
  let read : Fin 4 → Fin 3 ⊕ Fin 1 := ![.inr 0,.inl 0,.inl 1,.inl 2]
  (trackWidthFormula.{u}.relabel recoverWidth ⊓ addressTrackFormula.{u}.relabel read).iExs (Fin 1)

namespace World
variable (W : World.{u})

theorem realize_trackWidth (t w : W.X) :
    trackWidthFormula.{u}.Realize ![t,w] ↔ w.val ≠ ∅ ∧
      ∃ p : Fin 2 → ↥W.X, trackMarkersFormula.{u}.Realize ![t,p 0,p 1] ∧
        mulFormula.{u}.Realize ![p 1,w,w] := by
  have three (v : Fin 3 → ↥W.X) : v = ![v 0,v 1,v 2] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j => rw [Fin.eq_zero j]; rfl
  rw [trackWidthFormula,Formula.realize_inf,Formula.realize_iExs]
  refine and_congr (((DF.var.{u} (I := Fin 2) 1).eq DF.zero).neg.choose_spec W ![t,w]) ?_
  refine exists_congr fun p => ?_
  rw [Formula.realize_inf,Formula.realize_relabel,Formula.realize_relabel]
  exact and_congr (iff_of_eq (congrArg (fun v => trackMarkersFormula.{u}.Realize v) (three _)))
    (iff_of_eq (congrArg (fun v => mulFormula.{u}.Realize v) (three _)))

theorem trackWidthFormula_zero (t : W.X) :
    ¬ trackWidthFormula.{u}.Realize ![t,⟨∅,W.empty⟩] :=
  fun h => ((W.realize_trackWidth _ _).mp h).1 rfl

theorem realize_singleTrack (t s i : W.X) :
    singleTrackFormula.{u}.Realize ![t,s,i] ↔ ∃ w : W.X,
      trackWidthFormula.{u}.Realize ![t,w] ∧ addressTrackFormula.{u}.Realize ![w,t,s,i] := by
  have two (v : Fin 2 → ↥W.X) : v = ![v 0,v 1] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rw [Fin.eq_zero j]; rfl
  have four (v : Fin 4 → ↥W.X) : v = ![v 0,v 1,v 2,v 3] := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j => rw [Fin.eq_zero j]; rfl
  rw [singleTrackFormula,Formula.realize_iExs]
  have step (v : Fin 1 → ↥W.X) :
      trackWidthFormula.{u}.Realize (Sum.elim ![t,s,i] v ∘ ![.inl 0,.inr 0]) ∧
        addressTrackFormula.{u}.Realize (Sum.elim ![t,s,i] v ∘ ![.inr 0,.inl 0,.inl 1,.inl 2]) ↔
      trackWidthFormula.{u}.Realize ![t,v 0] ∧ addressTrackFormula.{u}.Realize ![v 0,t,s,i] :=
    and_congr (iff_of_eq (congrArg (fun x => trackWidthFormula.{u}.Realize x) (two _)))
      (iff_of_eq (congrArg (fun x => addressTrackFormula.{u}.Realize x) (four _)))
  simp only [Formula.realize_inf,Formula.realize_relabel,step]
  exact ⟨fun ⟨v,h⟩ => ⟨v 0,h⟩,fun ⟨w,h⟩ => ⟨fun _ => w,h⟩⟩

variable {a : Ordinal.{u}} (E : a.ToType → a.ToType → Prop) (r : a.ToType) {t : W.X}

/-- For a genuine track the internal width test has exactly the original solution. -/
theorem trackWidthFormula_iff (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) (w : W.X) :
    trackWidthFormula.{u}.Realize ![t,w] ↔ w.val = a.toZFSet := by
  rw [W.realize_trackWidth]
  constructor
  · rintro ⟨_,p,hp,hm⟩
    have h := (W.trackMarkersFormula_iff E r ht (p 0) (p 1)).mp hp
    obtain ⟨ho,_,e⟩ := (W.mulFormula_iff (p 1) w w).mp hm
    have eq : w.val.rank = a :=
      trackSquare_strictMono.injective (Ordinal.toZFSet_injective (e.symm.trans h.2))
    exact ho.toZFSet_rank_eq.symm.trans (congrArg Ordinal.toZFSet eq)
  · intro hw
    have hw' : w = (⟨_,W.index_mem ha⟩ : W.X) := Subtype.ext hw
    subst w
    let u : W.X := ⟨_,W.index_mem (W.root_cut_lt ha r)⟩
    let v : W.X := ⟨_,W.product_mem ha ha⟩
    refine ⟨?_,![u,v],(W.trackMarkersFormula_iff E r ht u v).mpr ⟨rfl,rfl⟩,
      (W.mulFormula_toZFSet ha ha v).mpr rfl⟩
    change a.toZFSet ≠ ∅
    rw [← Ordinal.toZFSet_zero,Ordinal.toZFSet_injective.ne_iff]
    exact (track_positive r).ne'

theorem unique_trackWidth (ha : a < W.κ.ord) (ht : t.val = ordinalTrack E r) :
    ∃! w : W.X, trackWidthFormula.{u}.Realize ![t,w] :=
  ⟨⟨_,W.index_mem ha⟩,(W.trackWidthFormula_iff E r ha ht _).mpr rfl,
    fun w h => Subtype.ext ((W.trackWidthFormula_iff E r ha ht w).mp h)⟩

/-- The delimiter is a member of the supplied track. Thus its ordinal
and the smaller or equal width are bounded without a further hypothesis. -/
theorem width_lt_of_track (ht : t.val = ordinalTrack E r) : a < W.κ.ord := by
  have h := (W.track_markers_present E r ht).2.1
  have hs : a*a < W.κ.ord :=
    (W.H.toZFSet_mem_iff W.A).mp (W.tr.mem_trans h t.property)
  exact (Ordinal.le_mul_left a (track_positive r)).trans_lt hs

theorem unique_trackGreatest (ht : t.val = ordinalTrack E r) :
    ∃! u : W.X, W.trackGreatest t.val u.val :=
  ⟨⟨_,W.tr.mem_trans (W.track_markers_present E r ht).1 t.property⟩,
    (W.greatest_track_iff E r ht _).mpr rfl,
    fun u h => Subtype.ext ((W.greatest_track_iff E r ht u.val).mp h)⟩

theorem unique_after_greatest (ht : t.val = ordinalTrack E r) (u : W.X)
    (hu : W.trackGreatest t.val u.val) :
    ∃! v : W.X, W.trackGreatest (t.val \ {u.val}) v.val := by
  rw [(W.greatest_track_iff E r ht _).mp hu]
  exact ⟨⟨_,W.tr.mem_trans (W.track_markers_present E r ht).2.1 t.property⟩,
    (W.second_track_iff E r ht _).mpr rfl,
    fun v h => Subtype.ext ((W.second_track_iff E r ht v.val).mp h)⟩

/-- Width elimination for a supplied single track. The existing address
reader is used at the unique internal width. -/
theorem singleTrackFormula_iff (ht : t.val = ordinalTrack E r) (s i : W.X) :
    singleTrackFormula.{u}.Realize ![t,s,i] ↔
      s.val = ordRelation E ∧ i.val = (r : Ordinal).toZFSet := by
  have ha := W.width_lt_of_track E r ht
  rw [W.realize_singleTrack]
  constructor
  · rintro ⟨w,hw,h⟩
    have e : w = (⟨_,W.index_mem ha⟩ : W.X) :=
      Subtype.ext ((W.trackWidthFormula_iff E r ha ht w).mp hw)
    subst w
    exact (W.read_addressTrack E r ha ht s i).mp h
  · intro h
    exact ⟨⟨_,W.index_mem ha⟩,(W.trackWidthFormula_iff E r ha ht _).mpr rfl,
      (W.read_addressTrack E r ha ht s i).mpr h⟩

theorem unique_singleTrack (ht : t.val = ordinalTrack E r) :
    ∃! p : ↥W.X × ↥W.X, singleTrackFormula.{u}.Realize ![t,p.1,p.2] := by
  have ha := W.width_lt_of_track E r ht
  refine ⟨(⟨_,W.ordRelation_mem E r ha ht⟩,⟨_,W.index_mem (r.toOrd.property.trans ha)⟩),
    (W.singleTrackFormula_iff E r ht _ _).mpr ⟨rfl,rfl⟩,?_⟩
  intro p hp
  have h := (W.singleTrackFormula_iff E r ht p.1 p.2).mp hp
  exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)

theorem singleTrack_root_iff (ht : t.val = ordinalTrack E r) (i : W.X) :
    (∃ s : W.X, singleTrackFormula.{u}.Realize ![t,s,i]) ↔
      i.val = (r : Ordinal).toZFSet := by
  constructor
  · rintro ⟨s,h⟩
    exact ((W.singleTrackFormula_iff E r ht s i).mp h).2
  · intro h
    exact ⟨⟨_,W.ordRelation_mem E r (W.width_lt_of_track E r ht) ht⟩,
      (W.singleTrackFormula_iff E r ht _ i).mpr ⟨rfl,h⟩⟩

theorem unique_singleTrack_root (ht : t.val = ordinalTrack E r) :
    ∃! i : W.X, ∃ s : W.X, singleTrackFormula.{u}.Realize ![t,s,i] :=
  ⟨⟨_,W.index_mem (r.toOrd.property.trans (W.width_lt_of_track E r ht))⟩,
    (W.singleTrack_root_iff E r ht _).mpr rfl,
    fun i h => Subtype.ext ((W.singleTrack_root_iff E r ht i).mp h)⟩

/-- Width zero cannot carry a distinguished point. The old empty table
calculation is retained and even a proposed empty width is rejected. -/
theorem zero_track_guard (s : W.X) :
    edgeAddresses (0 : Ordinal.{u}) = ∅ ∧ rootAddresses (0 : Ordinal.{u}) = ∅ ∧
    (¬ ∃ (D : (0 : Ordinal.{u}).ToType → (0 : Ordinal.{u}).ToType → Prop)
      (i : (0 : Ordinal.{u}).ToType), s.val = ordinalTrack D i) ∧
    ¬ trackWidthFormula.{u}.Realize ![s,⟨∅,W.empty⟩] :=
  ⟨zero_addresses.1,zero_addresses.2,no_zero_track s.val,W.trackWidthFormula_zero s⟩

/-- At width one the root has index zero. The two markers are two and
one whether the sole possible edge is present or absent. -/
theorem one_track_readback
    (D : (1 : Ordinal.{u}).ToType → (1 : Ordinal.{u}).ToType → Prop)
    (j : (1 : Ordinal.{u}).ToType) (ht : t.val = ordinalTrack D j) :
    (∀ u v : W.X, trackMarkersFormula.{u}.Realize ![t,u,v] ↔
      u.val = (1+1 : Ordinal.{u}).toZFSet ∧ v.val = (1 : Ordinal.{u}).toZFSet) ∧
    (∀ w : W.X, trackWidthFormula.{u}.Realize ![t,w] ↔ w.val = (1 : Ordinal.{u}).toZFSet) ∧
    (∀ s i : W.X, singleTrackFormula.{u}.Realize ![t,s,i] ↔
      s.val = ordRelation D ∧ i.val = ∅) ∧
    (∃! p : ↥W.X × ↥W.X, singleTrackFormula.{u}.Realize ![t,p.1,p.2]) := by
  have hj : (j : Ordinal) = 0 := Order.lt_one_iff.mp j.toOrd.property
  refine ⟨?_,W.trackWidthFormula_iff D j (W.width_lt_of_track D j ht) ht,?_,
    W.unique_singleTrack D j ht⟩
  · intro u v
    rw [W.trackMarkersFormula_iff D j ht,one_mul,tag,hj,add_zero]
  · intro s i
    rw [W.singleTrackFormula_iff D j ht,hj,Ordinal.toZFSet_zero]

/-- For an empty relation the two markers alone form a real track in X.
No track membership assumption is needed in this case. -/
theorem edgeless_track (ha : a < W.κ.ord) (j : a.ToType) :
    ∃ s : W.X, s.val = ordinalTrack (fun _ _ => False) j ∧
      s.val = {(tag (a*a) j).toZFSet,(a*a).toZFSet} ∧
      (∀ w : W.X, trackWidthFormula.{u}.Realize ![s,w] ↔ w.val = a.toZFSet) ∧
      (∀ d i : W.X, singleTrackFormula.{u}.Realize ![s,d,i] ↔
        d.val = ∅ ∧ i.val = (j : Ordinal).toZFSet) := by
  let D : a.ToType → a.ToType → Prop := fun _ _ => False
  have he : edges D = ∅ := by
    apply (ZFSet.eq_empty _).mpr
    intro z h
    obtain ⟨_,_,_,hD,_⟩ := ZFSet.mem_sep.mp h
    exact hD
  have hr : ordRelation D = ∅ := by
    apply (ZFSet.eq_empty _).mpr
    intro z h
    obtain ⟨_,_,_,_,hD⟩ := ZFSet.mem_sep.mp h
    exact hD
  let s : W.X := ⟨_, W.ins (W.index_mem (W.root_cut_lt ha j)) (W.singleton (W.product_mem ha ha))⟩
  have h : s.val = ordinalTrack D j := by
    rw [ordinalTrack,he]
    rfl
  refine ⟨s,h,rfl,W.trackWidthFormula_iff D j ha h,?_⟩
  intro d i
  rw [W.singleTrackFormula_iff D j h,hr]

/-- The external equation identifies the supplied presentation. Neither
the width nor the presenting relation is a parameter of the final formula. -/
theorem read_singleTrack (ht : t.val = ordinalTrack E r) :
    a < W.κ.ord ∧ a.toZFSet ∈ W.X ∧ ordRelation E ∈ W.X ∧ (r : Ordinal).toZFSet ∈ W.X ∧
    (∃! w : W.X, trackWidthFormula.{u}.Realize ![t,w]) ∧
    (∀ w : W.X, trackWidthFormula.{u}.Realize ![t,w] ↔ w.val = a.toZFSet) ∧
    (∀ s i : W.X, singleTrackFormula.{u}.Realize ![t,s,i] ↔
      s.val = ordRelation E ∧ i.val = (r : Ordinal).toZFSet) ∧
    (∃! p : ↥W.X × ↥W.X, singleTrackFormula.{u}.Realize ![t,p.1,p.2]) ∧
    (∃! i : W.X, ∃ s : W.X, singleTrackFormula.{u}.Realize ![t,s,i]) := by
  have ha := W.width_lt_of_track E r ht
  exact ⟨ha,W.index_mem ha,W.ordRelation_mem E r ha ht,W.index_mem (r.toOrd.property.trans ha),
    W.unique_trackWidth E r ha ht,W.trackWidthFormula_iff E r ha ht,
    W.singleTrackFormula_iff E r ht,W.unique_singleTrack E r ht,W.unique_singleTrack_root E r ht⟩

end World
end IU.CardinalFoundation.Relative.Internal
