import IUActualRelativePredicateHistory

/-!
# Relative class membership at an upper level and one elementary cut

The independent predicate P is an element. The formula reads one terminal
pair at a time. The cut need only be elementary in the original two-relation
language. Its predicate may differ from the upper one.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal
open FirstOrder FirstOrder.Language Mark
universe u
attribute [local instance] structureOnX

theorem map_three {M N : Type*} (f : M → N) (x y z : M) :
    f ∘ ![x,y,z] = ![f x,f y,f z] := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => rw [Fin.eq_zero j]; rfl

theorem map_two {M N : Type*} (f : M → N) (x y : M) :
    f ∘ ![x,y] = ![f x,f y] := by
  apply funext
  rw [Fin.forall_fin_two]
  exact ⟨rfl,rfl⟩

/-- At [z,a,P], quantify the Kuratowski pair (a,z) and ask whether it is
the terminal pair of a bounded history for P through a. -/
def stageValueFor : language.Formula (Fin 3) :=
  let pair := (DF.var.{u} (I := Fin 3) 1).pair (DF.var 0)
  let args : Fin 3 → Fin 3 ⊕ Fin 1 := ![.inr 0,.inl 1,.inl 2]
  (pair.2.choose ⊓ terminalFor.{u}.relabel args).iExs (Fin 1)

/-- At [y,a,P], ask for the stage value z and require y ∈ z. -/
def stageMemberFor : language.Formula (Fin 3) :=
  let args : Fin 3 → Fin 3 ⊕ Fin 1 := ![.inr 0,.inl 1,.inl 2]
  let mem : language.Formula (Fin 3 ⊕ Fin 1) :=
    Relations.formula₂ Rel.mem (.var (.inl 0)) (.var (.inr 0))
  (stageValueFor.{u}.relabel args ⊓ mem).iExs (Fin 1)

/-- At [y,P], the terminal test also guards the quantified ordinal. -/
def classFor : language.Formula (Fin 2) :=
  existsSecond (n := 1) stageMemberFor.{u}

/-- The only free argument is y. Bind all five decoded entries and
give the unmarked predicate at position four to the class test. -/
def decodedClassFor : language.Formula (Fin 1) :=
  let args : Fin 2 → Fin 1 ⊕ Fin 5 := ![.inl 0,.inr 4]
  (twoTracksFormula.{u}.relabel Sum.inr ⊓ classFor.{u}.relabel args).iExs (Fin 5)

theorem realize_classFor {M : Type*} [language.Structure M] (y P : M) :
    classFor.{u}.Realize ![y,P] ↔ ∃ a : M, stageMemberFor.{u}.Realize ![y,a,P] :=
  realize_existsSecond (n := 1) stageMemberFor.{u} y ![P]

theorem realize_decodedClassFor {M : Type*} [language.Structure M] (y : M) :
    decodedClassFor.{u}.Realize ![y] ↔
      ∃ v : Fin 5 → M, twoTracksFormula.{u}.Realize v ∧ classFor.{u}.Realize ![y,v 4] := by
  rw [decodedClassFor,Formula.realize_iExs]
  refine exists_congr fun v => ?_
  rw [Formula.realize_inf,Formula.realize_relabel,Sum.elim_comp_inr,
    Formula.realize_relabel,map_two]
  rfl

namespace World
variable (W : World.{u})

theorem stageValueFor_iff (z a P : W.X) :
    stageValueFor.{u}.Realize ![z,a,P] ↔
      ∃ b < W.κ.ord, a.val = b.toZFSet ∧ z.val = W.level P.val b := by
  have pair := (DF.var.{u} (I := Fin 3) 1).pair (DF.var 0)
  have test : stageValueFor.{u}.Realize ![z,a,P] ↔
      ∃ p : W.X, p.val = ZFSet.pair a.val z.val ∧ terminalFor.{u}.Realize ![p,a,P] := by
    rw [stageValueFor,Formula.realize_iExs]
    simp only [Formula.realize_inf,Formula.realize_relabel,map_three,pair.2.choose_spec]
    exact ⟨fun ⟨v,h⟩ => ⟨v 0,h⟩,fun ⟨p,h⟩ => ⟨fun _ => p,h⟩⟩
  rw [test]
  constructor
  · rintro ⟨p,hp,t⟩
    obtain ⟨b,hb,ha,e⟩ := (W.terminalFor_iff P p a).mp t
    exact ⟨b,hb,ha,(ZFSet.pair_inj.mp (hp.symm.trans e)).2⟩
  · rintro ⟨b,hb,ha,hz⟩
    let p : W.X := ⟨_,W.pair a.property z.property⟩
    exact ⟨p,rfl,(W.terminalFor_iff P p a).mpr ⟨b,hb,ha,ZFSet.pair_inj.mpr ⟨ha,hz⟩⟩⟩

theorem stageMemberFor_iff (y a P : W.X) :
    stageMemberFor.{u}.Realize ![y,a,P] ↔
      ∃ b < W.κ.ord, a.val = b.toZFSet ∧ y.val ∈ W.level P.val b := by
  have test : stageMemberFor.{u}.Realize ![y,a,P] ↔
      ∃ z : W.X, stageValueFor.{u}.Realize ![z,a,P] ∧ y.val ∈ z.val := by
    rw [stageMemberFor,Formula.realize_iExs]
    simp only [Formula.realize_inf,Formula.realize_relabel,map_three,Formula.realize_rel₂]
    exact ⟨fun ⟨v,h⟩ => ⟨v 0,h⟩,fun ⟨z,h⟩ => ⟨fun _ => z,h⟩⟩
  rw [test]
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨b,hb,e,r⟩ := (W.stageValueFor_iff z a P).mp hz
    exact ⟨b,hb,e,r ▸ hy⟩
  · rintro ⟨b,hb,e,hy⟩
    let z : W.X := ⟨_,(W.boundedFor P hb).2.1⟩
    exact ⟨z,(W.stageValueFor_iff z a P).mpr ⟨b,hb,e,rfl⟩,hy⟩

theorem classFor_iff (y P : W.X) :
    classFor.{u}.Realize ![y,P] ↔ y.val ∈ W.level P.val W.κ.ord := by
  rw [realize_classFor,W.H.limit_iff P.val (Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le)]
  constructor
  · rintro ⟨a,t⟩
    obtain ⟨b,hb,_,hy⟩ := (W.stageMemberFor_iff y a P).mp t
    exact ⟨b,hb,hy⟩
  · rintro ⟨b,hb,hy⟩
    exact ⟨⟨_,W.index_mem hb⟩,(W.stageMemberFor_iff _ _ _).mpr ⟨b,hb,rfl,hy⟩⟩

theorem classFor_subset (P : W.X) : W.level P.val W.κ.ord ⊆ W.X := by
  intro y hy
  obtain ⟨b,hb,h⟩ :=
    (W.H.limit_iff P.val (Cardinal.isSuccLimit_ord W.inc.aleph0_lt.le) y).mp hy
  exact W.tr.mem_trans h (W.boundedFor P hb).2.1

theorem decodedClassFor_iff {d γ : Ordinal.{u}} {A : ZFSet.{u}}
    (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) (y : W.X) :
    decodedClassFor.{u}.Realize ![y] ↔ y.val ∈ W.level A W.κ.ord := by
  rw [realize_decodedClassFor]
  have read (v : Fin 5 → ↥W.X) (t : twoTracksFormula.{u}.Realize v) :
      classFor.{u}.Realize ![y,v 4] ↔ y.val ∈ W.level A W.κ.ord := by
    rw [W.classFor_iff,((W.twoTracksFormula_iff E r hA hB v).mp t).2.2.2.2]
  obtain ⟨v,hv,_⟩ := W.unique_twoTracks E r hA hB
  exact ⟨fun ⟨w,t,h⟩ => (read w t).mp h,fun h => ⟨v,hv,(read v hv).mpr h⟩⟩

end World

theorem map_one {M N : Type*} (f : M → N) (x : M) :
    f ∘ ![x] = ![f x] := by
  funext j
  rw [Fin.eq_zero j]
  rfl

namespace World
variable (W : World.{u}) {i : Ordinal.{u}} {C : ZFSet.{u}}
local notation "Y" => W.level C i

/-- Reflect a closed existential block. This also works before we know
that the lower carrier has a member. -/
theorem reflect_block (e : Elementary C Y W.A W.X) {n : ℕ}
    (φ : language.Formula (Fin n)) :
    (∃ v : Fin n → ↥W.X, φ.Realize v) ↔
      ∃ w : Fin n → ↥Y, @Formula.Realize language _ (structureOn C Y) _ φ w := by
  let := structureOn C Y
  have h := e.choose_spec
    ((φ.relabel (Sum.inr : Fin n → Fin 0 ⊕ Fin n)).iExs (Fin n)) Fin.elim0
  simpa only [Formula.realize_iExs,Formula.realize_relabel,Sum.elim_comp_inr] using h

/-- The cut cannot be zero or a successor. Reflect the empty set and
the successor of each ordinal already in the lower domain. -/
theorem cut_isSuccLimit (e : Elementary C Y W.A W.X) : Order.IsSuccLimit i := by
  let := structureOn C Y
  have tr := W.H.transitive C i
  rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
  constructor
  · let z : W.X := ⟨_,W.empty⟩
    obtain ⟨w,t⟩ := (W.reflect_block e zeroFormula).mp
      ⟨![z],(realize_zeroFormula W.A W.X W.tr z).mpr rfl⟩
    have ew : w = ![w 0] := by
      funext j
      rw [Fin.eq_zero j]
      rfl
    rw [ew] at t
    have hw : (∅ : ZFSet.{u}) ∈ Y := (realize_zeroFormula C Y tr (w 0)).mp t ▸ (w 0).property
    intro eq
    rw [eq,W.H.zero] at hw
    exact ZFSet.notMem_empty _ hw
  · intro b hb
    let x : Y := ⟨_,(W.H.toZFSet_mem_iff C).mpr hb⟩
    let u := inclusion e.choose x
    have h := e.choose_spec (existsSecond (n := 0) succFormula) ![x]
    rw [map_one] at h
    have step : (∃ t : W.X, succFormula.Realize ![u,t]) ↔ ∃ t : Y, succFormula.Realize ![x,t] :=
      (realize_existsSecond (n := 0) succFormula u ![]).symm.trans
        (h.trans (realize_existsSecond (n := 0) succFormula x ![]))
    let s : W.X := ⟨_,W.ins u.property u.property⟩
    obtain ⟨t,ht⟩ := step.mp ⟨s,(realize_succFormula W.A W.X W.tr u s).mpr rfl⟩
    have eq : t.val = insert b.toZFSet b.toZFSet := (realize_succFormula C Y tr x t).mp ht
    have ht' := t.property
    rw [eq,← Ordinal.toZFSet_add_one] at ht'
    exact (W.H.toZFSet_mem_iff C).mp ht'

/-- When the upper tuple is unique, the lower formula has a unique
solution too. Its inclusion is the entire original tuple. -/
theorem reflect_twoTracks (e : Elementary C Y W.A W.X)
    (v : Fin 5 → ↥W.X) (hv : twoTracksFormula.{u}.Realize v)
    (uniq : ∀ w : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize w → w = v) :
    letI := structureOn C Y
    (∃! w : Fin 5 → ↥Y, twoTracksFormula.{u}.Realize w) ∧
    (∀ w : Fin 5 → ↥Y, twoTracksFormula.{u}.Realize w ↔ inclusion e.choose ∘ w = v) ∧
    ∀ j, (v j).val ∈ Y := by
  let := structureOn C Y
  have read (w : Fin 5 → ↥Y) :
      twoTracksFormula.{u}.Realize w ↔ inclusion e.choose ∘ w = v := by
    rw [← e.choose_spec twoTracksFormula.{u} w]
    exact ⟨uniq _,fun eq => eq.symm ▸ hv⟩
  obtain ⟨w,hw⟩ := (W.reflect_block e twoTracksFormula.{u}).mp ⟨v,hv⟩
  have ew := (read w).mp hw
  refine ⟨⟨w,hw,?_⟩,read,?_⟩
  · intro t ht
    have eq := ((read t).mp ht).trans ew.symm
    exact funext fun j => Subtype.ext (congrArg (fun x : W.X => x.val) (congrFun eq j))
  · intro j
    rw [← ew]
    exact (w j).property

/-- Compare the fixed value formula by elementarity. The bound on b
comes from membership of the actual input ordinal in the lower stage. -/
theorem lower_stageValueFor (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X) (z a P : Y) :
    @Formula.Realize language _ (structureOn C Y) _ stageValueFor.{u} ![z,a,P] ↔
      ∃ b < i, a.val = b.toZFSet ∧ z.val = W.level P.val b := by
  rw [← e.choose_spec stageValueFor.{u} ![z,a,P],map_three,W.stageValueFor_iff]
  constructor
  · rintro ⟨b,_,hb,hz⟩
    have h : b.toZFSet ∈ Y := (show a.val = b.toZFSet from hb) ▸ a.property
    exact ⟨b,(W.H.toZFSet_mem_iff C).mp h,hb,hz⟩
  · rintro ⟨b,hb,ha,hz⟩
    exact ⟨b,hb.trans hi,ha,hz⟩

theorem lower_stageMemberFor (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X) (y a P : Y) :
    @Formula.Realize language _ (structureOn C Y) _ stageMemberFor.{u} ![y,a,P] ↔
      ∃ b < i, a.val = b.toZFSet ∧ y.val ∈ W.level P.val b := by
  rw [← e.choose_spec stageMemberFor.{u} ![y,a,P],map_three,W.stageMemberFor_iff]
  constructor
  · rintro ⟨b,_,hb,hy⟩
    have h : b.toZFSet ∈ Y := (show a.val = b.toZFSet from hb) ▸ a.property
    exact ⟨b,(W.H.toZFSet_mem_iff C).mp h,hb,hy⟩
  · rintro ⟨b,hb,ha,hy⟩
    exact ⟨b,hb.trans hi,ha,hy⟩

/-- Reflect a single actual value at every index below the cut. No
bounded history theorem is assumed for the lower structure. -/
theorem lower_value_mem (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X)
    (P : Y) {b : Ordinal.{u}} (hb : b < i) : W.level P.val b ∈ Y := by
  let := structureOn C Y
  let a : Y := ⟨_,(W.H.toZFSet_mem_iff C).mpr hb⟩
  let j := inclusion e.choose
  have h := e.choose_spec (Schemas.hasOutput (m := 2) stageValueFor.{u}) ![a,P]
  rw [map_two,Schemas.realize_hasOutput,Schemas.realize_hasOutput] at h
  let z : W.X := ⟨_,(W.boundedFor (j P) (hb.trans hi)).2.1⟩
  have hz := (W.stageValueFor_iff z (j a) (j P)).mpr ⟨b,hb.trans hi,rfl,rfl⟩
  obtain ⟨w,hw⟩ := h.mp ⟨z,hz⟩
  obtain ⟨c,_,ha,eq⟩ := (W.lower_stageValueFor hi e w a P).mp hw
  have bc : b = c := Ordinal.toZFSet_injective ha
  rw [bc,← eq]
  exact w.property

/-- Eliminate the quantified index in the lower domain itself. -/
theorem lower_classFor (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X) (y P : Y) :
    @Formula.Realize language _ (structureOn C Y) _ classFor.{u} ![y,P] ↔
      y.val ∈ W.level P.val i := by
  let := structureOn C Y
  rw [realize_classFor,W.H.limit_iff P.val (W.cut_isSuccLimit e)]
  constructor
  · rintro ⟨a,t⟩
    obtain ⟨b,hb,_,hy⟩ := (W.lower_stageMemberFor hi e y a P).mp t
    exact ⟨b,hb,hy⟩
  · rintro ⟨b,hb,hy⟩
    let a : Y := ⟨_,(W.H.toZFSet_mem_iff C).mpr hb⟩
    exact ⟨a,(W.lower_stageMemberFor hi e y a P).mpr ⟨b,hb,rfl,hy⟩⟩

theorem lower_classFor_subset (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X) (P : Y) :
    W.level P.val i ⊆ Y := by
  intro y hy
  obtain ⟨b,hb,h⟩ := (W.H.limit_iff P.val (W.cut_isSuccLimit e) y).mp hy
  exact (W.H.transitive C i).mem_trans h (W.lower_value_mem hi e P hb)

/-- On parameters from the cut the two actual relative levels agree about
membership. The proof transfers just the fixed binary class test. -/
theorem lower_classFor_trace (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X)
    (y P : Y) : y.val ∈ W.level P.val W.κ.ord ↔ y.val ∈ W.level P.val i := by
  have h := e.choose_spec classFor.{u} ![y,P]
  rw [map_two,W.classFor_iff,W.lower_classFor hi e] at h
  exact h

/-- A packed upper predicate determines the unique tuple in the lower
structure by elementarity. The lower interpretation need not itself be
presented as a pack. In particular the width and marker are below i. -/
theorem decoded_at_cut (hi : i < W.κ.ord) (e : Elementary C Y W.A W.X)
    {d γ : Ordinal.{u}} {A : ZFSet.{u}} (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    letI := structureOn C Y
    ∃ v : Fin 5 → ↥W.X, twoTracksFormula.{u}.Realize v ∧ (v 4).val = A ∧
      (∃! w : Fin 5 → ↥Y, twoTracksFormula.{u}.Realize w) ∧
      (∀ w : Fin 5 → ↥Y, twoTracksFormula.{u}.Realize w ↔ inclusion e.choose ∘ w = v) ∧
      d < i ∧ γ < i ∧ A ∈ Y ∧
      ∀ y : Y, decodedClassFor.{u}.Realize ![y] ↔ y.val ∈ W.level A i := by
  let := structureOn C Y
  obtain ⟨v,t,uniq⟩ := W.unique_twoTracks E r hA hB
  obtain ⟨unique,read,inside⟩ := W.reflect_twoTracks e v t uniq
  obtain ⟨hd,_,_,hg,hp⟩ := (W.twoTracksFormula_iff E r hA hB v).mp t
  have smallD := (W.H.toZFSet_mem_iff C (a := i) (b := d)).mp (hd ▸ inside 0)
  have smallG := (W.H.toZFSet_mem_iff C (a := i) (b := γ)).mp (hg ▸ inside 3)
  refine ⟨v,t,hp,unique,read,smallD,smallG,hp ▸ inside 4,?_⟩
  intro y
  rw [realize_decodedClassFor]
  have test (w : Fin 5 → ↥Y) (hw : twoTracksFormula.{u}.Realize w) :
      classFor.{u}.Realize ![y,w 4] ↔ y.val ∈ W.level A i := by
    have q : (w 4).val = A :=
      (congrArg (fun x : W.X => x.val) (congrFun ((read w).mp hw) 4)).trans hp
    rw [W.lower_classFor hi e,q]
  obtain ⟨w,hw,_⟩ := unique
  exact ⟨fun ⟨s,hs,h⟩ => (test s hs).mp h,fun h => ⟨w,hw,(test w hw).mpr h⟩⟩

/-- The actual cut from the supplied good point. The same parameter-free
unary formula reads the two classes, and the smaller is exactly the trace
of the upper relative level on the supplied lower domain. -/
theorem decodedClassFor_cut (hi : i < W.κ.ord)
    (e : Elementary (W.A ∩ i.toZFSet) (W.level (W.A ∩ i.toZFSet) i) W.A W.X)
    {d γ : Ordinal.{u}} {A : ZFSet.{u}} (E : d.ToType → d.ToType → Prop) (r : d.ToType)
    (hA : A ⊆ γ.toZFSet) (hB : W.A = TwoTracks.pack E r γ A) :
    let B := W.A ∩ i.toZFSet
    let Z := W.level B i
    letI := structureOn B Z
    Order.IsSuccLimit i ∧ d < i ∧ γ < i ∧ A ∈ Z ∧
    (∃! w : Fin 5 → ↥Z, twoTracksFormula.{u}.Realize w) ∧
    (∀ w : Fin 5 → ↥Z, twoTracksFormula.{u}.Realize w → (w 4).val = A) ∧
    (∀ b < i, W.level A b ∈ Z) ∧ W.level A i ⊆ Z ∧ W.level A W.κ.ord ⊆ W.X ∧
    (∀ y : W.X, decodedClassFor.{u}.Realize ![y] ↔ y.val ∈ W.level A W.κ.ord) ∧
    (∀ y : Z, decodedClassFor.{u}.Realize ![y] ↔ y.val ∈ W.level A i) ∧
    W.level A W.κ.ord ∩ Z = W.level A i := by
  let B := W.A ∩ i.toZFSet
  let Z := W.level B i
  let := structureOn B Z
  obtain ⟨v,_,hp,unique,read,hd,hg,ha,lower⟩ := W.decoded_at_cut hi e E r hA hB
  let P : Z := ⟨A,ha⟩
  have sub : W.level A i ⊆ Z := W.lower_classFor_subset hi e P
  refine ⟨W.cut_isSuccLimit e,hd,hg,ha,unique,?_,fun _ hb => W.lower_value_mem hi e P hb,
    sub,W.classFor_subset (inclusion e.choose P),W.decodedClassFor_iff E r hA hB,lower,?_⟩
  · intro w hw
    exact (congrArg (fun x : W.X => x.val) (congrFun ((read w).mp hw) 4)).trans hp
  · apply ZFSet.ext
    intro z
    rw [ZFSet.mem_inter]
    exact ⟨fun ⟨h,hz⟩ => (W.lower_classFor_trace hi e ⟨z,hz⟩ P).mp h,
      fun h => ⟨(W.lower_classFor_trace hi e ⟨z,sub h⟩ P).mpr h,sub h⟩⟩

end World
end IU.CardinalFoundation.Relative.Internal
