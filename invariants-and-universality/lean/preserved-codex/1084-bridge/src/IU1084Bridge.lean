import IU1084Law
import IU1083Fixed

/-! # §10.8.4. Conventional ZFC, preservation and the actual random stages

The two imports have one owner for every shared declaration. The old law and
comparison proofs are consumed unchanged. All constructions below use the
membership relation on the given transitive set and its actual name extension.

The final application is conditional on IU1084.UpdatedNullSections and
IU1084.OldProduct. Those two protected calculations are outside this file.
-/

/- ConventionalGround.lean -/
/-! Preserve satisfaction through the two actual membership languages.
The finite environment is embedded into the first positions of an infinite
assignment. No enumeration of formulas inside the transitive set is needed. -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
abbrev Z := ZFSet.{0}
variable {M N : Z}

open IU1083 (Form sat FullZFC Covers)

def translate {n : ℕ} : Form n → Formula
  | .mem i j => .mem i.val j.val
  | .eq i j => .eq i.val j.val
  | .conj p q => .imp (.imp (translate p) (.imp (translate q) .bot)) .bot
  | .neg p => .imp (translate p) .bot
  | .ex p => .imp (.all (.imp (translate p) .bot)) .bot

def agrees {n : ℕ} (s : Env M) (e : Fin n → Z) := ∀ i, (s i.val).val = e i

theorem agrees_push {n : ℕ} {s : Env M} {e : Fin n → Z} (h : agrees s e) (x : ↥M) :
    agrees (push x s) (Fin.cons x.val e) := by
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => simpa [push] using h j

theorem translates {n : ℕ} (p : Form n) (s : Env M) (e : Fin n → Z) (h : agrees s e) :
    (translate p).holds belongs s ↔ sat M p e := by
  induction p generalizing s with
  | mem i j => simp only [translate,Formula.holds,belongs,h i,h j,sat]
  | eq i j => simp only [translate,Formula.holds,Subtype.ext_iff,h i,h j,sat]
  | conj p q ih jh =>
    simp only [translate,Formula.holds,sat,ih s e h,jh s e h]
    tauto
  | neg p ih =>
    simp only [translate,Formula.holds,sat,ih s e h]
  | ex p ih =>
    simp only [translate,Formula.holds,sat]
    constructor
    · intro H
      by_contra hn
      exact H fun x hx => hn ⟨_,x.property,(ih _ _ (agrees_push h x)).mp hx⟩
    · rintro ⟨x,hx,hp⟩ H
      exact H ⟨_,hx⟩ ((ih _ _ (agrees_push h ⟨x,hx⟩)).mpr hp)

theorem assign (h : Ground M) {n : ℕ} (e : Fin n → Z) (he : ∀ i, e i ∈ M) :
    ∃ s : Env M, agrees s e := by
  refine ⟨fun i => if hi : i < n then ⟨_,he ⟨i,hi⟩⟩ else ⟨_,h.empty⟩,?_⟩
  intro i
  simp [i.isLt]

theorem separates (h : Ground M) {n : ℕ} (p : Form (n+1)) (e : Fin n → Z)
    (he : ∀ i, e i ∈ M) (a : Z) (ha : a ∈ M) :
    a.sep (fun z => sat M p (Fin.cons z e)) ∈ M := by
  obtain ⟨s,hs⟩ := assign h e he
  apply h.cut ha (Q := fun t => (translate p).holds belongs t) s
  · exact ⟨_,fun _ => Iff.rfl⟩
  · exact fun x => translates p _ _ (agrees_push hs x)

theorem collects (h : Ground M) {n : ℕ} (p : Form (n+2)) (e : Fin n → Z)
    (he : ∀ i, e i ∈ M) (a : Z) (ha : a ∈ M) :
    ∃ b ∈ M, ∀ x ∈ a, (∃ y ∈ M, sat M p (Fin.cons y (Fin.cons x e))) →
      ∃ y ∈ b, sat M p (Fin.cons y (Fin.cons x e)) := by
  obtain ⟨s,hs⟩ := assign h e he
  obtain ⟨b,H⟩ := Levels.collection h (translate p) s ⟨a,ha⟩
  refine ⟨_,b.property,?_⟩
  rintro x hx ⟨y,hy,hp⟩
  let x' : ↥M := ⟨_,h.transitive.mem_trans hx ha⟩
  have tr (z : ↥M) := translates p _ _ (agrees_push (agrees_push hs x') z)
  obtain ⟨z,hz,hz'⟩ := H x' hx ⟨⟨y,hy⟩,(tr _).mpr hp⟩
  exact ⟨_,hz,(tr _).mp hz'⟩

theorem ordinal_image (h : Ground M) (U : ZFCModel.{1}) (e : U.obj ≃ ↥M)
    (he : ∀ x y, U.mem x y ↔ (e x).val ∈ (e y).val)
    {b : U.obj} (hb : U.Ordinal b) : (e b).val.IsOrdinal := by
  have pull {a : U.obj} {y : Z} (hy : y ∈ (e a).val) :
      ∃ t, U.mem t a ∧ (e t).val = y := by
    obtain ⟨t,ht⟩ := e.surjective ⟨_,h.transitive.mem_trans hy (e a).property⟩
    exact ⟨t,(he _ _).mpr (by rw [ht]; exact hy),congrArg Subtype.val ht⟩
  have tr {a : U.obj} (ha : U.isTrans a) : (e a).val.IsTransitive := by
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := pull hx
    obtain ⟨v,hv,rfl⟩ := pull hy
    exact (he _ _).mp (ha _ hu _ hv)
  rw [isOrdinal_iff_forall_mem_isTransitive]
  refine ⟨tr hb.1,fun y hy => ?_⟩
  obtain ⟨u,hu,rfl⟩ := pull hy
  exact tr (hb.2.1 _ hu)

theorem ground_cover (h : Ground M) (x : Z) (hx : x ∈ M) :
    ∃ a ∈ M, a.IsOrdinal ∧ ∃ f ∈ M, Covers x a f := by
  obtain ⟨U,e,he⟩ := h.model
  obtain ⟨u,hu⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨a,ha,f,hf,inj,_⟩ := U.laws.choice u
  have op (t i) : (e (U.ordered t i)).val = pair (e t).val (e i).val := by
    unfold Sets.ordered Sets.singleton
    rw [Choice.upair_iso U e he h.transitive,Choice.upair_iso U e he h.transitive,
      Choice.upair_iso U e he h.transitive,pair_eq_singleton]
    rfl
  have atIndex {z i} (hp : pair z i ∈ (e f).val) :
      ∃ t, U.mem t u ∧ z = (e t).val ∧ i = (e (U.app f t)).val := by
    obtain ⟨p,hp'⟩ := e.surjective ⟨_,h.transitive.mem_trans hp (e f).property⟩
    obtain ⟨t,ht,rfl⟩ := hf.1 p ((he _ _).mpr (by rw [hp']; exact hp))
    have eq := congrArg Subtype.val hp'
    rw [op] at eq
    exact ⟨t,ht,(pair_inj.mp eq).1.symm,(pair_inj.mp eq).2.symm⟩
  refine ⟨_,(e a).property,ordinal_image h U e he ha,_,(e f).property,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht⟩ := e.surjective ⟨_,h.transitive.mem_trans hz hx⟩
    have k := hf.2 t ((he _ _).mpr (by rw [ht,hu]; exact hz))
    refine ⟨_,(he _ _).mp k.1,?_⟩
    simpa only [op,ht] using (he _ _).mp k.2
  · intro y _ z _ i _ hy hz
    obtain ⟨v,hv,rfl,rfl⟩ := atIndex hy
    obtain ⟨w,hw,rfl,hw'⟩ := atIndex hz
    exact congrArg (fun t => (e t).val) (inj _ _ hv hw (e.injective (Subtype.ext hw')))

theorem full (h : Ground M) : FullZFC M :=
  ⟨h.transitive,h.infinity,fun _ hx _ hy => h.upair hx hy,fun _ hx => h.union hx,
    fun _ hx => h.power hx,ground_cover h,separates h,collects h⟩

end IU1084.Bridge
end

/- StageFinite.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1082.Conventional

def unitOrder (h : Ground M) : InternalForcing M where
  down := fun hy hx => h.transitive.mem_trans hx hy
  carrier := {∅}
  orderCode := prod {∅} {∅}
  carrier_mem := h.chk.toGroundBase.singleton h.empty
  order_mem := h.chk.toGroundBase.prod (h.chk.toGroundBase.singleton h.empty)
    (h.chk.toGroundBase.singleton h.empty)
  order_sub := fun _ hp => hp
  refl := fun p => pair_mem_prod.mpr ⟨p.property,p.property⟩
  trans := fun {p _ r} _ _ => pair_mem_prod.mpr ⟨p.property,r.property⟩

theorem unitGeneric (h : Ground M) : Generic (unitOrder h) Set.univ := by
  let p : (unitOrder h).Conditions := ⟨∅,mem_singleton.mpr rfl⟩
  refine ⟨⟨p,trivial⟩,fun a b _ _ => ⟨a,trivial,(unitOrder h).refl a,
    pair_mem_prod.mpr ⟨a.property,b.property⟩⟩,fun _ _ _ _ => trivial,?_⟩
  intro D _ _ dense
  obtain ⟨q,_,hq⟩ := dense p
  exact ⟨q,trivial,hq⟩

theorem unitExt (h : Ground M) : extension (unitOrder h) Set.univ = M := by
  let P := unitOrder h
  have e : filterSet P Set.univ = P.carrier := by
    apply ZFSet.ext
    intro x
    constructor
    · intro hx
      obtain ⟨q,rfl⟩ := ZFSet.mem_range.mp hx
      exact q.val.property
    · exact fun hx => (mem_filterSet P Set.univ ⟨x,hx⟩).mpr trivial
  have hsub := Value.extension_subset P Set.univ h
    (show filterSet P Set.univ ∈ M by rw [e]; exact P.carrier_mem) (fun _ hx => hx)
  exact ZFSet.ext fun _ => ⟨fun hx => hsub hx,fun hx => Forcing.sub h P (unitGeneric h) hx⟩

theorem finiteGround (h : Ground M) (k : ModelsFixed M) : FiniteFragment M := by
  have hrec := k.part recursiveSentences (by simp [parts1082])
  have H := finite_of_sentences (unitOrder h) (ctm_of_modelsFixed k).models
    (k.part tableSentences (by simp [parts1082]))
    (k.part nameSentences (by simp [parts1082]))
    (k.part powerSentences (by simp [parts1082]))
    (k.part moveSentences (by simp [parts1082]))
    (fun s hs => hrec s (List.mem_append.mpr (.inl hs))) h.infinity (unitGeneric h)
  rwa [unitExt] at H

theorem stage_eq (k : ModelsFixed M) (S : RandomModel M) :
    S = (ctm_of_modelsFixed k).random := S.unique _

theorem extension_eq (k : ModelsFixed M) (S : RandomModel M) (x : Cantor) :
    S.ext x = extension (ctm_of_modelsFixed k).random.P ((ctm_of_modelsFixed k).random.G x) :=
  (ctm_of_modelsFixed k).extension_unique S x

theorem randomFinite (k : ModelsFixed M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M) :
    FiniteFragment (S.ext x) ∧ Counted.Recursion (S.ext x) := by
  rw [extension_eq k S]
  exact (ctm_of_modelsFixed k).forcing _ ((ctm_of_modelsFixed k).random.generic hx)

end IU1084.Bridge
end

/- StageTheory.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1082.Conventional

theorem sentences (h : Ground M) :
    ∀ s ∈ IU1083.fixedZFC1083, s.Realize M [] :=
  IU1083.fixedZFC1083_of_full (full h)

theorem realizes (h : Ground M) (s : IUActualGroundForcing.Membership.Formula)
    (hs : s ∈ fixedZFC1082) : s.Realize M [] :=
  IU1083.FO.full_use (P := fun V => s.Realize V []) (full h) (IU1083.FO.Provider.every s hs)

theorem fixed (h : Ground M) : ModelsFixed M :=
  (IU1083.package1083 M h.count h.transitive (sentences h)).2.1

theorem ctm (h : Ground M) : CTM M := ctm_of_modelsFixed (fixed h)

theorem measures : MeasureTables where
  positive h := (ctm h).toRandomFragment.positive
  labels h := (ctm h).toRandomFragment.labels

theorem symmetry : SymmetryInput := fun h => (ctm h).symmetry

theorem finite : FiniteInput := fun h => finiteGround h (fixed h)

theorem same_carrier (h : Ground M) : (h.stage (measureTables measures symmetry)).P.carrier =
    RandomRaw.carrier M := rfl

theorem same_order (h : Ground M) : (h.stage (measureTables measures symmetry)).P.orderCode =
    RandomRaw.order M := rfl

theorem updatedFinite (h : Ground M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M) :
    FiniteFragment (S.ext x) ∧ Counted.Recursion (S.ext x) :=
  randomFinite (fixed h) S hx

theorem addition (h : Ground M) :
    ∃ t ∈ M, ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ t ↔ i + j = k := by
  have hrec := (fixed h).part recursiveSentences (by simp [parts1082])
  exact addTable (ctm h).random.P (ctm h).models
    (fun s hs => hrec s (List.mem_append.mpr (.inl hs))) h.infinity

end IU1084.Bridge
end

/- StringTables.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 hiding Z
open IU1083.FO IU1083.FO.Text IU1083.FO.Represented IU1083.FO.Streams IU1083.FO.Numbers
namespace Words

def enumerate (i : ℕ) : Word :=
  if h : ∃ w, tag w = nat i then h.choose else []

theorem onto : Function.Surjective enumerate := by
  intro w
  refine ⟨Encodable.encode w,?_⟩
  have h : ∃ t, tag t = nat (Encodable.encode w) := ⟨w,rfl⟩
  rw [enumerate,dite_eq_left h]
  exact tag_inj h.choose_spec

theorem index (i : ℕ) (x : Z) :
    ((nat i ∈ words ∧ x = nat i) ∨ (nat i ∉ words ∧ x = tag [])) ↔ tag (enumerate i) = x := by
  by_cases h : ∃ w, tag w = nat i
  · have k : nat i ∈ words := mem_range.mpr h
    rw [enumerate,dite_eq_left h,h.choose_spec]
    simp only [k,true_and,not_true,false_and,or_false,eq_comm]
  · have k : nat i ∉ words := fun e => h (mem_range.mp e)
    rw [enumerate,dite_eq_right h]
    simp only [k,false_and,not_false_eq_true,true_and,false_or,eq_comm]

variable (h : Ground M)
include h

theorem tags : graph (fun i => tag (enumerate i)) ∈ M := by
  have b := full_use (full h) basic
  have t : Represented (fun _ (e : IU1083.FO.Env 4) =>
      (e 1 ∈ e 2 ∧ e 0 = e 1) ∨ (e 1 ∉ e 2 ∧ e 0 = e 3)) :=
    ((member 1 2).both (equal 0 1)).either ((member 1 2).no.both (equal 0 3))
  apply full_use (full h) (make t) _ ((nilIn.push (tag_in b [])).push (full_use (P := fun V => words ∈ V) (full h) words_mem))
  exact fun i => ⟨tag_in b _, fun x _ => index i x⟩

theorem lengths : graph (fun i => nat (enumerate i).length) ∈ M := by
  have b := full_use (full h) basic
  have t : Represented (fun N (e : IU1083.FO.Env 3) =>
      ∃ w ∈ N, pair (e 1) w ∈ e 2 ∧ Length w (e 0)) := by
    apply Represented.some
    apply both
    · apply pairMem
    · apply length_def
  apply full_use (full h) (make t) _ (nilIn.push (tags h))
  intro i
  refine ⟨natural b _,fun x _ => ?_⟩
  change (∃ w ∈ M, pair (nat i) w ∈ graph (fun j => tag (enumerate j)) ∧ Length w x) ↔ _
  simp only [mem_graph]
  constructor
  · rintro ⟨_,_,rfl,hx⟩
    exact ((length_tag _ _).mp hx).symm
  · rintro rfl
    exact ⟨_,tag_in b _,rfl,(length_tag _ _).mpr rfl⟩

theorem cylinders : Coded M (fun i => cylinderCode (enumerate i)) := by
  have b := full_use (full h) basic
  have a := full_use (full h) arithmetic
  have t : Represented (fun N (e : IU1083.FO.Env 6) =>
      ∃ w ∈ N, pair (e 1) w ∈ e 2 ∧ Cylinder.Encodes N (e 3) (e 4) (e 5) w (e 0)) := by
    apply Represented.some
    apply both
    · apply pairMem
    · apply Cylinder.encodes_def
  apply full_use (full h) (make t) _
    ((((nilIn.push (natural b 1)).push (natural b 0)).push (Cylinder.empty_mem b a)).push (tags h))
  intro i
  refine ⟨full_use (full h) Cylinder.cylinder _,fun y _ => ?_⟩
  change (∃ w ∈ M, pair (nat i) w ∈ graph (fun j => tag (enumerate j)) ∧
    Cylinder.Encodes M Code.empty.raw (nat 0) (nat 1) w y) ↔ _
  simp only [mem_graph]
  have k := Cylinder.encodes_iff b a (full_use (full h) Cylinder.rows) (enumerate i) y
  constructor
  · rintro ⟨_,_,rfl,hx⟩
    exact k.mp hx
  · exact fun H => ⟨_,tag_in b _,rfl,k.mpr H⟩

omit h in
def Entry (l w z o x : Z) :=
  ∃ i ∈ l, (Digit w i ∧ x = pair i o) ∨ (¬Digit w i ∧ x = pair i z)

omit h in
theorem entry_def {n : ℕ} (l w z o x : Fin n) :
    Represented (fun _ e => Entry (e l) (e w) (e z) (e o) (e x)) := by
  unfold Entry
  apply existsIn
  apply either
  · apply both
    · apply digit_def
    · apply pairEq
  · apply both
    · apply no
      apply digit_def
    · apply pairEq

omit h in
theorem entry_iff (w : Word) (x : Z) :
    Entry (nat w.length) (tag w) (nat 0) (nat 1) x ↔ x ∈ stringCode w := by
  rw [stringCode,mem_range]
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨j,hj,rfl⟩ := in_nat hi
    rw [digit_iff w hj] at he
    refine ⟨⟨j,hj⟩,?_⟩
    rcases he with ⟨h',rfl⟩|⟨h',rfl⟩ <;> simp [List.get_eq_getElem,h']
  · rintro ⟨⟨i,hi⟩,rfl⟩
    refine ⟨_,nat_lt.mpr hi,?_⟩
    rw [digit_iff w hi]
    by_cases he : w[i] = true <;> simp [List.get_eq_getElem,he]

theorem strings_mem (w : Word) : stringCode w ∈ M := by
  have b := full_use (full h) basic
  have H := full_use (full h) (Represented.sep (entry_def (n:=5) 1 2 3 4 0)) _
    ((((nilIn.push (natural b 1)).push (natural b 0)).push (tag_in b w)).push (natural b w.length))
    _ (h.chk.toGroundBase.prod h.infinity h.infinity)
  refine Eq.mp (congrArg (fun a : Z => a ∈ M) ?_) H
  apply ZFSet.ext
  intro x
  rw [mem_sep]
  change (_ ∧ Entry (nat w.length) (tag w) (nat 0) (nat 1) x) ↔ _
  rw [entry_iff]
  refine and_iff_right_of_imp ?_
  intro hx
  obtain ⟨i,rfl⟩ := mem_range.mp hx
  exact pair_mem_prod.mpr ⟨nat_omega _,nat_omega _⟩

theorem strings : graph (fun i => stringCode (enumerate i)) ∈ M := by
  have b := full_use (full h) basic
  have t : Represented (fun N (e : IU1083.FO.Env 5) =>
      ∃ w ∈ N, pair (e 1) w ∈ e 2 ∧ ∃ l ∈ N, Length w l ∧
      ∀ x ∈ N, x ∈ e 0 ↔ Entry l w (e 3) (e 4) x) := by
    apply Represented.some
    apply both
    · apply pairMem
    apply Represented.some
    apply both
    · apply length_def
    apply every
    apply equiv
    · apply member
    · apply entry_def
  apply full_use (full h) (make t) _
    (((nilIn.push (natural b 1)).push (natural b 0)).push (tags h))
  intro i
  refine ⟨strings_mem h _,fun y hy => ?_⟩
  change (∃ w ∈ M, pair (nat i) w ∈ graph (fun j => tag (enumerate j)) ∧
    ∃ l ∈ M, Length w l ∧ ∀ x ∈ M, x ∈ y ↔ Entry l w (nat 0) (nat 1) x) ↔ _
  simp only [mem_graph]
  constructor
  · rintro ⟨_,_,rfl,l,_,hl,u⟩
    obtain rfl := (length_tag _ _).mp hl
    refine ZFSet.ext fun x => ?_
    simp only [entry_iff] at u
    exact ⟨fun hx => (u x (b.trans.mem_trans hx (strings_mem h _))).mpr hx,
      fun hx => (u x (b.trans.mem_trans hx hy)).mp hx⟩
  · rintro rfl
    exact ⟨_,tag_in b _,rfl,_,natural b _,(length_tag _ _).mpr rfl,
      fun x _ => (entry_iff _ _).symm⟩

theorem roster : ZFSet.range stringCode ∈ M := by
  have e : ZFSet.range (fun i => stringCode (enumerate i)) = ZFSet.range stringCode := by
    apply ZFSet.ext
    intro x
    rw [mem_range,mem_range]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨w,rfl⟩
      obtain ⟨i,rfl⟩ := onto w
      exact ⟨i,rfl⟩
  rw [← e]
  exact full_use (full h) Streams.image _ (strings h)

end Words
end IU1084.Bridge
end

/- CylinderPrices.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (Word cylinderCode cylinder_denote)
open MeasureTheory Laws
open scoped ENNReal

namespace Words
abbrev test (i : ℕ) := cylinderCode (enumerate i)

theorem cone_eq (w : Word) : (cylinderCode w).denote = cone w := by
  rw [cylinder_denote]
  ext x
  exact PiNat.mem_wordCylinder_iff

theorem weight (w : Word) : fairHaar (cone w) = (2⁻¹)^w.length := by
  have H := IU1083.Bracket.weight w.length ({w.get} : Finset (Fin w.length → Bool))
  rw [← cone_eq,cylinder_denote]
  simpa [one_div,ENNReal.inv_pow] using H

theorem price (h : Ground M) {c : ℕ → Code} (hc : Coded M c) :
    Matrix M (fun j k => law c (cone (enumerate j)) < (2⁻¹)^(enumerate k).length) := by
  let S := (ctm h).random
  have a := Syntax.compose h S (symmetry h).toPullbackClosure hc (cylinders h)
  obtain ⟨t,ht,e⟩ := Compare.less h measures S (symmetry h) a (cylinders h)
  refine ⟨t,ht,fun j k => ?_⟩
  simp only [e,← Compare.law_mass,cone_eq,← weight]
  let : IsProbabilityMeasure (law c) := Conditional.probability c
  exact ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)

theorem exact_price (c : ℕ → Code) (n i j : ℕ) :
    (∃ k, (enumerate k).length = n+1+i ∧
      law c (cone (enumerate j)) < (2⁻¹)^(enumerate k).length) ↔
    law c (cone (enumerate j)) < budget n i := by
  have e : budget n i = (2⁻¹)^(n+1+i) := by rw [pow_add,pow_succ,budget]
  rw [e]
  constructor
  · rintro ⟨k,hk,t⟩
    rwa [hk] at t
  · intro t
    obtain ⟨k,hk⟩ := onto (List.replicate (n+1+i) false)
    refine ⟨k,by simp [hk],?_⟩
    simpa only [hk,List.length_replicate] using t

end Words
end IU1084.Bridge
end

/- StageCylinders.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (cylinderCode)
open Laws
open scoped ENNReal

namespace Words

def Fits (O one A L T n i j : Z) :=
  ∃ u ∈ O, ∃ l ∈ O, ∃ k ∈ O,
    pair (pair n one) u ∈ A ∧ pair (pair u i) l ∈ A ∧ pair k l ∈ L ∧ pair j k ∈ T

abbrev lengthsGraph := graph (fun i => nat (enumerate i).length)
abbrev stringsGraph := graph (fun i => stringCode (enumerate i))
abbrev codesGraph := graph (fun i => (test i).raw)

theorem fits_iff {A T : Z} {c : ℕ → Code}
    (add : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ A ↔ i+j=k)
    (cmp : ∀ j k, pair (nat j) (nat k) ∈ T ↔
      law c (cone (enumerate j)) < (2⁻¹)^(enumerate k).length) (n i j : ℕ) :
    Fits ZFSet.omega (nat 1) A lengthsGraph T (nat n) (nat i) (nat j) ↔
      law c (cone (enumerate j)) < budget n i := by
  rw [← exact_price]
  constructor
  · rintro ⟨u,hu,l,hl,k,hk,a,b,d,t⟩
    obtain ⟨r,rfl⟩ := (omega_iff _).mp hu
    obtain ⟨s,rfl⟩ := (omega_iff _).mp hl
    obtain ⟨q,rfl⟩ := (omega_iff _).mp hk
    obtain rfl := (add _ _ _).mp a
    obtain rfl := (add _ _ _).mp b
    exact ⟨q,nat_injective ((mem_graph (fun i => nat (enumerate i).length) q _).mp d),(cmp _ _).mp t⟩
  · rintro ⟨k,e,t⟩
    exact ⟨_,nat_omega _,_,nat_omega _,_,nat_omega k,(add n 1 _).mpr rfl,
      (add _ i _).mpr rfl,(mem_graph (fun i => nat (enumerate i).length) k _).mpr (congrArg nat e),(cmp _ _).mpr t⟩

def Row (M O one A L T F G x : Z) :=
  ∃ n ∈ O, ∃ i ∈ O, ∃ j ∈ O, ∃ u ∈ M, ∃ v ∈ M, ∃ w ∈ M,
    x = pair (pair n i) (pair v w) ∧ pair i u ∈ F ∧ pair j v ∈ F ∧ pair j w ∈ G ∧
      (∀ z ∈ u, z ∈ v) ∧ Fits O one A L T n i j

set_option maxHeartbeats 1500000 in
theorem rowD (h : Ground M) : D (fun s : Env M =>
    Row M (s 1).val (s 2).val (s 3).val (s 4).val (s 5).val (s 6).val (s 7).val (s 0).val) := by
  unfold Row Fits
  first_order h

theorem row_iff (h : Ground M) {A T : Z} {c : ℕ → Code}
    (add : ∀ i j k, pair (pair (nat i) (nat j)) (nat k) ∈ A ↔ i+j=k)
    (cmp : ∀ j k, pair (nat j) (nat k) ∈ T ↔
      law c (cone (enumerate j)) < (2⁻¹)^(enumerate k).length) (n i : ℕ) (p : Z) :
    Row M ZFSet.omega (nat 1) A lengthsGraph T stringsGraph codesGraph
      (pair (pair (nat n) (nat i)) p) ↔
    ∃ s, p = pair (stringCode s) (cylinderCode s).raw ∧ endExtends (enumerate i) s ∧
      law c (cone s) < budget n i := by
  constructor
  · rintro ⟨a,_,b,_,j,hj,u,_,v,_,w,_,e,h₁,h₂,h₃,h₄,h₅⟩
    obtain ⟨ee,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp ee
    obtain ⟨k,rfl⟩ := (omega_iff _).mp hj
    obtain rfl := (mem_graph _ _ _).mp h₁
    obtain rfl := (mem_graph _ _ _).mp h₂
    obtain rfl := (mem_graph _ _ _).mp h₃
    exact ⟨_,rfl,(code_prefix _ _).mp (fun _ hz => h₄ _ hz),(fits_iff add cmp n i k).mp h₅⟩
  · rintro ⟨s,rfl,e,lt⟩
    obtain ⟨j,rfl⟩ := onto s
    exact ⟨_,nat_omega n,_,nat_omega i,_,nat_omega j,_,strings_mem h _,_,strings_mem h _,
      _,Syntax.entry h (cylinders h) j,rfl,(mem_graph _ _ _).mpr rfl,(mem_graph _ _ _).mpr rfl,
      (mem_graph _ _ _).mpr rfl,fun _ hz => (code_prefix _ _).mpr e hz,
      (fits_iff add cmp n i j).mpr lt⟩

theorem allTables : CylinderTables := by
  intro V h c hc
  obtain ⟨T,hT,cmp⟩ := price h hc
  obtain ⟨A,hA,add⟩ := addition h
  let B := ZFSet.range (fun i => (test i).raw)
  have hb : B ∈ V := IU1083.FO.full_use (full h) IU1083.FO.Streams.image _ (cylinders h)
  let X := prod (prod ZFSet.omega ZFSet.omega) (prod (ZFSet.range stringCode) B)
  have hx : X ∈ V := h.chk.toGroundBase.prod (h.chk.toGroundBase.prod h.infinity h.infinity)
    (h.chk.toGroundBase.prod (roster h) hb)
  let P := Row V ZFSet.omega (nat 1) A lengthsGraph T stringsGraph codesGraph
  have ht : X.sep P ∈ V := h.cut hx (push ⟨_,h.infinity⟩ (push ⟨_,h.num 1⟩
    (push ⟨_,hA⟩ (push ⟨_,lengths h⟩ (push ⟨_,hT⟩ (push ⟨_,strings h⟩
    (fun _ => ⟨_,cylinders h⟩))))))) (rowD h) (fun _ => Iff.rfl)
  refine ⟨roster h,enumerate,cylinderCode,onto,cone_eq,_,ht,?_⟩
  intro n i p
  rw [mem_sep]
  have eq := row_iff h add cmp n i p
  constructor
  · exact fun hp => eq.mp hp.2
  · intro hp
    refine ⟨?_,eq.mpr hp⟩
    obtain ⟨s,rfl,_⟩ := hp
    obtain ⟨j,rfl⟩ := onto s
    exact pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨nat_omega n,nat_omega i⟩,
      pair_mem_prod.mpr ⟨mem_range.mpr ⟨_,rfl⟩,mem_range.mpr ⟨j,rfl⟩⟩⟩

end Words
end IU1084.Bridge
end

/- ExtensionChoice.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (Covers)
open IU1083.FO (up pn codedPairs)
namespace GenericChoice
variable (P : InternalForcing M) {G : Set P.Conditions} (hg : Generic P G)
local notation "ev" => val P G
local notation "W" => extension P G

theorem up_name {x y : Z} (hx : HereditaryName P x) (hy : HereditaryName P y) :
    HereditaryName P (up P.carrier x y) := by
  apply (hereditaryName_iff _ _).mpr
  intro e he
  obtain ⟨u,hu,p,hp,rfl⟩ := mem_prod.mp he
  refine ⟨u,⟨_,hp⟩,rfl,?_⟩
  rcases mem_pair.mp hu with rfl|rfl <;> assumption

theorem pn_name {x y : Z} (hx : HereditaryName P x) (hy : HereditaryName P y) :
    HereditaryName P (pn P.carrier x y) :=
  up_name P (up_name P hx hx) (up_name P hx hy)

include hg

theorem up_image (x y : Z) : ev (up P.carrier x y) = ({ev x,ev y} : Z) := by
  apply ZFSet.ext
  intro z
  rw [mem_val,mem_pair]
  obtain ⟨p,hp⟩ := hg.nonempty
  constructor
  · rintro ⟨u,q,e,_,rfl⟩
    exact (mem_pair.mp (pair_mem_prod.mp e).1).imp (congrArg (val P G)) (congrArg (val P G))
  · rintro (rfl|rfl)
    · exact ⟨x,p,pair_mem_prod.mpr ⟨mem_pair.mpr (.inl rfl),p.property⟩,hp,rfl⟩
    · exact ⟨y,p,pair_mem_prod.mpr ⟨mem_pair.mpr (.inr rfl),p.property⟩,hp,rfl⟩

theorem pn_image (x y : Z) : ev (pn P.carrier x y) = pair (ev x) (ev y) := by
  simp only [pn,up_image P hg,pair_eq_singleton]
  rfl

theorem cover (h : Ground M) (x : Z) (hx : x ∈ W) :
    ∃ a ∈ W, a.IsOrdinal ∧ ∃ f ∈ W, Covers x a f := by
  obtain ⟨τ,hτ,nτ,rfl⟩ := (mem_extension ..).mp hx
  have hX := h.union (h.union hτ)
  obtain ⟨a,ha,ord,J,hJ,e⟩ := ground_cover h _ hX
  obtain ⟨F,hF,hc⟩ := checkGraph P h.chk ha
  let Y := codedPairs P.carrier (sUnion (sUnion τ)) a J F
  have hY : Y ∈ M := IU1083.FO.full_use (full h) IU1083.FO.PairNames.pairs_mem
    _ P.carrier_mem _ hX _ ha _ hJ _ hF
  obtain ⟨L,hL,H⟩ := Forcing.envelope h P hg hY
  have corr := CheckFormula.correct P h.chk.toGroundBase hc.1
  have back {z i : Z} (ht : pair z i ∈ L) :
      ∃ u ∈ sUnion (sUnion τ), pair u i ∈ J ∧ z = ev u := by
    obtain ⟨v,hv,_,he⟩ := (H _).mp ht
    obtain ⟨⟨⟨u,j,w⟩,hu,hw⟩,rfl⟩ := mem_range.mp hv
    change pair z i = ev (pn P.carrier u.val w.val) at he
    rw [pn_image P hg,(CheckFormula.entry P corr hw).1,val_checkName P G hg.nonempty] at he
    obtain ⟨rfl,rfl⟩ := pair_inj.mp he
    exact ⟨_,u.property,hu,rfl⟩
  refine ⟨a,Forcing.sub h P hg ha,ord,L,hL,?_,?_⟩
  · intro z hz
    obtain ⟨u,p,hu,_,rfl⟩ := (mem_val ..).mp hz
    obtain ⟨i,hi,t⟩ := e.onto _ (child_bound hu)
    have hw := (CheckFormula.entry P corr (CheckFormula.canonical P h.chk.toGroundBase hc)).2.2 i hi
    refine ⟨i,hi,(H _).mpr ⟨pn P.carrier u (checkName P i),?_,
      pn_name P (hereditary_child P nτ hu) (hereditary_checkName _ _),?_⟩⟩
    · exact mem_range.mpr ⟨⟨(⟨_,child_bound hu⟩,⟨_,hi⟩,⟨_,right_mem hw⟩),t,hw⟩,rfl⟩
    · rw [pn_image P hg,val_checkName P G hg.nonempty]
  · intro z _ y _ i hi hz hy
    obtain ⟨u,hu,t,rfl⟩ := back hz
    obtain ⟨v,hv,r,rfl⟩ := back hy
    exact congrArg (val P G) (e.single u hu v hv i hi t r)

end GenericChoice
end IU1084.Bridge
end

/- RandomCollection.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open Forcing

theorem extension_collection (h : Ground M) (P : InternalForcing M)
    {G : Set P.Conditions} (hg : Generic P G) : Forcing.Collection (extension P G) := by
  rintro f u ⟨a,ha⟩
  obtain ⟨s,hs,rfl⟩ := liftEnv P G u
  obtain ⟨t,ht,hn,rfl⟩ := (mem_extension _ _ _).mp ha
  let A := prod (sUnion (sUnion t)) P.carrier
  have ha' : A ∈ M := h.chk.toGroundBase.prod (h.union (h.union ht)) P.carrier_mem
  let R' (e y : Z) := ∃ x ∈ M, ∃ q ∈ P.carrier, e = pair x q ∧
    name M P.carrier y ∧ forces P f (push y (push x s)) q
  obtain ⟨K,hK,hk⟩ := collect (R := R') (Levels.collection h) ha' (params P hs)
    (Q := fun u => ∃ x ∈ M, ∃ q ∈ (u 2).val, (u 1).val = pair x q ∧
      name M (u 2).val (u 0).val ∧ force M (u 2).val (u 3).val f
        (push (u 0).val (push x (fun i => (u (i+4)).val))) q) (by
        apply D.ex
        apply TermD.bex h (TermD.var 3)
        apply D.conj
        · first_order h
        exact (namesD h 4 2).conj (doubleD h f 4 5 2 1 0 6)) (fun _ _ => Iff.rfl)
  obtain ⟨B,hB,eB⟩ := envelope h P hg hK
  refine ⟨⟨_,hB⟩,?_⟩
  rintro ⟨x',hx'⟩ hin ⟨⟨y',hy'⟩,hf⟩
  obtain ⟨x,p,hxp,_,rfl⟩ := (mem_val P G t x').mp hin
  obtain ⟨y,hy,ny,rfl⟩ := (mem_extension _ _ _).mp hy'
  have hx := P.child_mem ht hxp
  have nx := hereditary_child P hn hxp
  have hxs := pushed P hs hx nx
  have hforce : Hits P G (forces P f (push y (push x s))) := by
    apply (truth h P hg f (pushed P hxs hy ny)).mp
    rw [eval_push P G hxs hy ny,eval_push P G hs hx nx]
    exact hf
  obtain ⟨q,hq,hyq⟩ := hforce
  have he : pair x q.val ∈ A := pair_mem_prod.mpr ⟨child_bound hxp,q.property⟩
  obtain ⟨w,hw,v,_,r,_,eq,nw,fw⟩ := hk _ he (h.transitive.mem_trans he ha')
    ⟨y,hy,x,hx,_,q.property,rfl,(name_iff h P hy).mpr ny,hyq⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  have hwm := h.transitive.mem_trans hw hK
  have hwn := (name_iff h P hwm).mp nw
  refine ⟨⟨_,(mem_extension _ _ _).mpr ⟨w,hwm,hwn,rfl⟩⟩,
    (eB _).mpr ⟨w,hw,hwn,rfl⟩,?_⟩
  have H := (truth h P hg f (pushed P hxs hwm hwn)).mpr ⟨q,hq,fw⟩
  rw [eval_push P G hxs hwm hwn,eval_push P G hs hx nx] at H
  exact H

end IU1084.Bridge
end

/- UpdatedTheory.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (Form sat FullZFC)
open IU1082.Conventional

theorem model_assign (z : Forcing.ZF N) {n : ℕ} (e : Fin n → Z) (he : ∀ i, e i ∈ N) :
    ∃ s : Env N, agrees s e := by
  refine ⟨fun i => if hi : i < n then ⟨_,he ⟨i,hi⟩⟩ else ⟨_,z.empty⟩,?_⟩
  intro i
  simp [i.isLt]

theorem generic_full (h : Ground M) (P : InternalForcing M)
    {G : Set P.Conditions} (hg : Generic P G) : FullZFC (extension P G) := by
  let z := Forcing.zf h P hg
  refine ⟨z.trans,z.infinity,z.pairs,z.unions,z.powers,GenericChoice.cover P hg h,?_,?_⟩
  · intro n p e he a ha
    obtain ⟨s,hs⟩ := model_assign z e he
    apply Forcing.separateSet h P hg ha (Q := fun t => (translate p).holds belongs t) s
    · exact ⟨_,fun _ => Iff.rfl⟩
    · exact fun x => translates p _ _ (agrees_push hs x)
  · intro n p e he a ha
    obtain ⟨s,hs⟩ := model_assign z e he
    obtain ⟨b,H⟩ := extension_collection h P hg (translate p) s ⟨a,ha⟩
    refine ⟨_,b.property,?_⟩
    rintro x hx ⟨y,hy,hp⟩
    let x' : ↥(extension P G) := ⟨_,z.trans.mem_trans hx ha⟩
    have tr (w : ↥(extension P G)) := translates p _ _ (agrees_push (agrees_push hs x') w)
    obtain ⟨w,hw,hw'⟩ := H x' hx ⟨⟨y,hy⟩,(tr _).mpr hp⟩
    exact ⟨_,hw,(tr _).mp hw'⟩

theorem updated_full (h : Ground M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M) :
    FullZFC (S.ext x) := generic_full h S.P (S.generic hx)

theorem updated_fixed (h : Ground M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M) :
    ModelsFixed (S.ext x) :=
  ⟨extension_count S _,ext_transitive _ _,fun s hs =>
    IU1083.FO.full_use (P := fun V => s.Realize V []) (updated_full h S hx)
      (IU1083.FO.Provider.every s hs)⟩

theorem updated_ctm (h : Ground M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M) :
    CTM (S.ext x) := ctm_of_modelsFixed (updated_fixed h S hx)

theorem updated_tables (h : Ground M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M) :
    let N := S.ext x
    RandomRaw.carrier N ∈ N ∧ RandomRaw.order N ∈ N ∧
    (∃ L ∈ N, RandomRaw.Labels N L) ∧ Symmetry N ∧ FiniteFragment N :=
  let u := updated_ctm h S hx
  ⟨u.positive,u.order,u.labels,u.symmetry,(updatedFinite h S hx).1⟩

theorem next_extension (h : Ground M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M)
    (T : RandomModel (S.ext x)) (y : Cantor) :
    T.ext y = extension (updated_ctm h S hx).random.P ((updated_ctm h S hx).random.G y) :=
  (updated_ctm h S hx).extension_unique T y
end IU1084.Bridge
end

/- OrdinalRuns.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (FullZFC Covers)
open IU1083.FO IU1083.FO.Represented
namespace Series
variable {a b c f g i j k t u v w x y z : Z} {n : ℕ}

abbrev Rule := Z → Z → Z → Z → Z → Prop
def Described (P : Rule) := ∀ {m : ℕ} (a b c y : Fin m),
  Represented (fun V e => P V (e a) (e b) (e c) (e y))

theorem ordDef (x : Fin n) : Represented (fun _ e => (e x).IsOrdinal) := by
  simp only [← Sentences.ord_iff,Sentences.Ord,Sentences.Trans]
  apply both
  · apply allIn
    apply allIn
    apply member
  · apply allIn
    apply allIn
    apply allIn
    apply member

variable {P : Rule}
def Eligible (P : Rule) (M a b c f i y : Z) :=
  y.IsOrdinal ∧ P M a b c y ∧ ∀ j ∈ i, ∃ z ∈ y, pair j z ∈ f

def Step (P : Rule) (M a b c f i y : Z) :=
  Eligible P M a b c f i y ∧ ∀ z ∈ y, ¬ Eligible P M a b c f i z

def Good (P : Rule) (M a b c f : Z) :=
  ∀ e ∈ f, ∃ i ∈ M, ∃ y ∈ M, e = pair i y ∧ Step P M a b c f i y

def At (P : Rule) (M a b c i y : Z) :=
  ∃ f ∈ M, Good P M a b c f ∧ pair i y ∈ f

def Ready (P : Rule) (M a b c i : Z) :=
  ∀ j ∈ i, ∃ y ∈ M, At P M a b c j y

theorem eligibleDef (d : Described P) (a b c f i y : Fin n) :
    Represented (fun V e => Eligible P V (e a) (e b) (e c) (e f) (e i) (e y)) := by
  unfold Eligible
  apply both
  · apply ordDef
  apply both
  · apply d
  apply allIn
  apply existsIn
  apply pairMem

theorem atDef (d : Described P) (a b c i y : Fin n) :
    Represented (fun V e => At P V (e a) (e b) (e c) (e i) (e y)) := by
  unfold At Good Step
  apply Represented.some
  apply both
  · apply allIn
    apply Represented.some
    apply Represented.some
    apply both
    · apply pairEq
    apply both
    · apply eligibleDef d
    apply allIn
    apply no
    apply eligibleDef d
  · apply pairMem

theorem Good.info (h : Good P M a b c f) (e : pair i y ∈ f) :
    i ∈ M ∧ y ∈ M ∧ Step P M a b c f i y := by
  obtain ⟨_,hi,_,hy,eq,r⟩ := h _ e
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact ⟨hi,hy,r⟩

theorem Good.unique (h : Good P M a b c f) (k : Good P M a b c g)
    (e : pair i x ∈ f) (t : pair i y ∈ g) : x = y := by
  induction i using ZFSet.inductionOn generalizing x y with
  | _ i ih =>
    have u := (h.info e).2.2
    have v := (k.info t).2.2
    rcases u.1.1.mem_trichotomous v.1.1 with l|l|l
    · exfalso
      refine v.2 _ l ⟨u.1.1,u.1.2.1,?_⟩
      intro j hj
      obtain ⟨p,hp,r⟩ := u.1.2.2 j hj
      obtain ⟨q,_,s⟩ := v.1.2.2 j hj
      exact ⟨_,(ih _ hj r s) ▸ hp,s⟩
    · exact l
    · exfalso
      refine u.2 _ l ⟨v.1.1,v.1.2.1,?_⟩
      intro j hj
      obtain ⟨p,_,r⟩ := u.1.2.2 j hj
      obtain ⟨q,hq,s⟩ := v.1.2.2 j hj
      exact ⟨_,(ih _ hj r s).symm ▸ hq,r⟩

theorem At.unique (h : At P M a b c i x) (k : At P M a b c i y) : x = y := by
  obtain ⟨_,_,u,e⟩ := h
  obtain ⟨_,_,v,t⟩ := k
  exact u.unique v e t

theorem At.info (h : At P M a b c i y) : y ∈ M ∧ y.IsOrdinal ∧ P M a b c y := by
  obtain ⟨_,_,u,e⟩ := h
  have k := (u.info e).2
  exact ⟨k.1,k.2.1.1,k.2.1.2.1⟩

theorem At.prior (h : At P M a b c i y) (hj : j ∈ i) : ∃ t ∈ y, At P M a b c j t := by
  obtain ⟨_,hf,u,e⟩ := h
  obtain ⟨t,ht,hk⟩ := (u.info e).2.2.1.2.2 j hj
  exact ⟨t,ht,_,hf,u,hk⟩

theorem At.lt (h : At P M a b c i y) (hj : j ∈ i) (k : At P M a b c j t) : t ∈ y := by
  obtain ⟨v,hv,hv'⟩ := h.prior hj
  rwa [k.unique hv']

theorem At.cofinal (oi : i.IsOrdinal) (h : At P M a b c i y) (hz : z ∈ y) (p : P M a b c z) :
    ∃ j ∈ i, At P M a b c j z := by
  induction i using ZFSet.inductionOn generalizing y with
  | _ i ih =>
    obtain ⟨f,hf,u,e⟩ := h
    by_contra fail
    have s := (u.info e).2.2
    have o := s.1.1.mem hz
    refine s.2 _ hz ⟨o,p,?_⟩
    intro j hj
    obtain ⟨t,_,ht⟩ := s.1.2.2 _ hj
    have r := (u.info ht).2.2
    rcases r.1.1.mem_trichotomous o with l|rfl|l
    · exact ⟨_,l,ht⟩
    · exact (fail ⟨_,hj,_,hf,u,ht⟩).elim
    · obtain ⟨q,hq,H⟩ := ih j hj (oi.mem hj) ⟨_,hf,u,ht⟩ l
      exact (fail ⟨q,oi.mem_trans hq hj,H⟩).elim

end Series
end IU1084.Bridge
end

/- OrdinalAssembly.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (FullZFC Covers)
open IU1083.FO IU1083.FO.Represented
namespace Series
variable {a b c f g i j k t u v w x y z : Z} {n : ℕ}
variable {P : Rule}

theorem At.dominates (oi : i.IsOrdinal) (h : At P M a b c i y) : i ⊆ y := by
  induction i using ZFSet.inductionOn generalizing y with
  | _ i ih =>
    intro j hj
    obtain ⟨t,ht,r⟩ := h.prior hj
    exact (oi.mem hj).mem_of_subset_of_mem h.info.2.1 (ih _ hj (oi.mem hj) r) ht

theorem At.inj (oi : i.IsOrdinal) (oj : j.IsOrdinal)
    (r : At P M a b c i t) (s : At P M a b c j t) : i = j := by
  rcases oi.mem_trichotomous oj with k|k|k
  · exact (mem_irrefl _ (s.lt k r)).elim
  · exact k
  · exact (mem_irrefl _ (r.lt k s)).elim

theorem Step.congr (s : Step P M a b c f i y)
    (e : ∀ j ∈ i, ∀ z, pair j z ∈ f ↔ pair j z ∈ g) : Step P M a b c g i y := by
  have k (v) : Eligible P M a b c f i v ↔ Eligible P M a b c g i v :=
    and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun j => forall_congr' fun hj => exists_congr fun z => and_congr_right fun _ =>
        e j hj z
  exact ⟨(k _).mp s.1,fun z hz h => s.2 z hz ((k _).mpr h)⟩

def Trace (P : Rule) (M a b c i f : Z) :=
  ∀ e, e ∈ f ↔ ∃ j ∈ i, ∃ y ∈ M, At P M a b c j y ∧ e = pair j y

theorem Trace.entry (u : Trace P M a b c i f) :
    pair j y ∈ f ↔ j ∈ i ∧ At P M a b c j y := by
  rw [u]
  constructor
  · rintro ⟨j',hj,_,_,s,e⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨hj,s⟩
  · exact fun ⟨hj,s⟩ => ⟨_,hj,_,s.info.1,s,rfl⟩

theorem Trace.good (oi : i.IsOrdinal) (u : Trace P M a b c i f) : Good P M a b c f := by
  intro e he
  obtain ⟨j,hj,t,ht,⟨g,mg,r,hg⟩,rfl⟩ := (u _).mp he
  refine ⟨_,(r.info hg).1,_,ht,rfl,((r.info hg).2.2).congr ?_⟩
  intro k hk z
  rw [u.entry]
  constructor
  · exact fun h => ⟨oi.mem_trans hk hj,_,mg,r,h⟩
  · rintro ⟨_,hz⟩
    obtain ⟨w,_,hw⟩ := (r.info hg).2.2.1.2.2 k hk
    rwa [hz.unique ⟨_,mg,r,hw⟩]

structure Context (P : Rule) (M a b c : Z) : Prop where
  full : FullZFC M
  ma : a ∈ M
  mb : b ∈ M
  mc : c ∈ M
  desc : Described P

theorem Context.bundle (H : Context P M a b c) (mi : i ∈ M) (r : Ready P M a b c i) :
    ∃ f ∈ M, Trace P M a b c i f := by
  have d : Represented (fun V (e : IU1083.FO.Env 5) =>
      ∃ y ∈ V, At P V (e 2) (e 3) (e 4) (e 1) y ∧ e 0 = pair (e 1) y) := by
    apply Represented.some
    apply both
    · apply atDef H.desc
    · apply pairEq
  have G := full_use H.full ground
  have E := full_use H.full d.image _ (((nilIn.push H.mc).push H.mb).push H.ma) _ mi
  change (∀ j ∈ i, ∃ e ∈ M, (∃ y ∈ M, At P M a b c j y ∧ e = pair j y) ∧
    ∀ v ∈ M, (∃ y ∈ M, At P M a b c j y ∧ v = pair j y) → v = e) →
    ∃ f ∈ M, ∀ e ∈ M, e ∈ f ↔ ∃ j ∈ i, ∃ y ∈ M, At P M a b c j y ∧ e = pair j y at E
  obtain ⟨f,mf,u⟩ := E (by
    intro j hj
    obtain ⟨y,hy,s⟩ := r j hj
    refine ⟨_,G.pair (H.full.trans.mem_trans hj mi) hy,⟨_,hy,s,rfl⟩,?_⟩
    rintro _ _ ⟨_,_,k,rfl⟩
    exact congrArg _ (k.unique s))
  refine ⟨f,mf,fun e => ⟨fun he => (u _ (H.full.trans.mem_trans he mf)).mp he,?_⟩⟩
  rintro ⟨j,hj,y,hy,r',rfl⟩
  exact (u _ (G.pair (H.full.trans.mem_trans hj mi) hy)).mpr ⟨_,hj,_,hy,r',rfl⟩

theorem Context.extend (H : Context P M a b c) (mi : i ∈ M) (oi : i.IsOrdinal)
    (mf : f ∈ M) (u : Trace P M a b c i f)
    (h : ∃ y ∈ M, Eligible P M a b c f i y) : ∃ y ∈ M, At P M a b c i y := by
  let A := {y : Z | y ∈ M ∧ Eligible P M a b c f i y}
  obtain ⟨y,⟨my,hy⟩,minimal⟩ := mem_wf.has_min A h
  have s : Step P M a b c f i y :=
    ⟨hy,fun z hz r => minimal z ⟨H.full.trans.mem_trans hz my,r⟩ hz⟩
  let T := insert (pair i y) f
  have G := full_use H.full ground
  have mT : T ∈ M := by
    unfold T
    rw [insert_eq]
    exact G.union (G.singleton (G.pair mi my)) mf
  have agree : ∀ j ∈ i, ∀ z, pair j z ∈ f ↔ pair j z ∈ T := by
    intro j hj z
    rw [show T = insert _ _ from rfl,mem_insert_iff,pair_inj]
    have ne : j ≠ i := fun e => mem_irrefl i (e ▸ hj)
    simp [ne]
  refine ⟨y,my,T,mT,?_,mem_insert _ _⟩
  intro e he
  rcases mem_insert_iff.mp he with rfl|k
  · exact ⟨i,mi,y,my,rfl,s.congr agree⟩
  · obtain ⟨j,mj,z,mz,rfl,t⟩ := u.good oi _ k
    have hj := (u.entry.mp k).1
    exact ⟨_,mj,_,mz,rfl,t.congr fun q hq => agree _ (oi.mem_trans hq hj)⟩

end Series
end IU1084.Bridge
end

/- OrdinalBounds.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (FullZFC Covers)
open IU1083.FO IU1083.FO.Represented
namespace Series
variable {a b c f g i j k t u v w x y z : Z} {n : ℕ}
variable {P : Rule}

theorem pairSep_iff {p : Z → Z → Prop} :
    pair x y ∈ pairSep p a b ↔ x ∈ a ∧ y ∈ b ∧ p x y := by
  rw [mem_pairSep]
  constructor
  · rintro ⟨_,hx,_,hy,e,t⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨hx,hy,t⟩
  · exact fun ⟨hx,hy,t⟩ => ⟨_,hx,_,hy,rfl,t⟩

theorem Context.bounded (H : Context P M a b c) (mu : u ∈ M) (ou : u.IsOrdinal)
    (bound : ∀ y, P M a b c y → y ∈ u) :
    ∃ i ∈ M, i.IsOrdinal ∧ ∃ f ∈ M, Trace P M a b c i f ∧ Ready P M a b c i ∧
      ∀ y, y.IsOrdinal → P M a b c y → ∃ j ∈ i, At P M a b c j y := by
  let B := {i : Z | i ∈ M ∧ i.IsOrdinal ∧ ¬∃ y ∈ M, At P M a b c i y}
  have ne : B.Nonempty := by
    refine ⟨u,mu,ou,?_⟩
    rintro ⟨y,_,r⟩
    exact mem_irrefl _ (r.dominates ou (bound _ r.info.2.2))
  obtain ⟨i,⟨mi,oi,fail⟩,least⟩ := mem_wf.has_min B ne
  have rr : Ready P M a b c i := by
    intro j hj
    by_contra h
    exact least j ⟨H.full.trans.mem_trans hj mi,oi.mem hj,h⟩ hj
  obtain ⟨f,mf,r⟩ := H.bundle mi rr
  refine ⟨i,mi,oi,f,mf,r,rr,?_⟩
  intro y oy py
  by_contra hn
  refine fail (H.extend mi oi mf r ⟨y,H.full.trans.mem_trans (bound y py) mu,oy,py,?_⟩)
  intro j hj
  obtain ⟨t,_,rt⟩ := rr j hj
  rcases rt.info.2.1.mem_trichotomous oy with e|rfl|e
  · exact ⟨_,e,r.entry.mpr ⟨hj,rt⟩⟩
  · exact (hn ⟨_,hj,rt⟩).elim
  · obtain ⟨k,hk,tk⟩ := rt.cofinal (oi.mem hj) e py
    exact (hn ⟨_,oi.mem_trans hk hj,tk⟩).elim

theorem Context.unbounded (H : Context P M a b c)
    (above : ∀ t ∈ M, t.IsOrdinal → ∃ y ∈ M, y.IsOrdinal ∧ P M a b c y ∧ t ∈ y)
    (mi : i ∈ M) (oi : i.IsOrdinal) : ∃ y ∈ M, At P M a b c i y := by
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    have rr : Ready P M a b c i :=
      fun j hj => ih _ hj (H.full.trans.mem_trans hj mi) (oi.mem hj)
    obtain ⟨f,mf,r⟩ := H.bundle mi rr
    have mt := full_use H.full Ranks.ranks _ mf
    obtain ⟨y,my,oy,py,hy⟩ := above _ mt (isOrdinal_toZFSet _)
    refine H.extend mi oi mf r ⟨y,my,oy,py,?_⟩
    intro j hj
    obtain ⟨z,_,rz⟩ := rr j hj
    have e : pair j z ∈ f := r.entry.mpr ⟨hj,rz⟩
    have hl : z.rank < f.rank := by
      have p : ({j,z} : Z) ∈ pair j z := mem_pair.mpr (.inr rfl)
      exact lt_trans (rank_lt_of_mem (mem_pair.mpr (.inr rfl) : z ∈ ({j,z} : Z)))
        (lt_trans (rank_lt_of_mem p) (rank_lt_of_mem e))
    refine ⟨z,oy.mem_trans ?_ hy,e⟩
    simpa only [rz.info.2.1.toZFSet_rank_eq] using Ordinal.toZFSet_mem_toZFSet_iff.mpr hl

def Bij (a b f : Z) :=
  (∀ x ∈ a, ∃ y ∈ b, pair x y ∈ f) ∧
  (∀ y ∈ b, ∃ x ∈ a, pair x y ∈ f) ∧
  (∀ x ∈ a, ∀ y ∈ b, ∀ z ∈ b, pair x y ∈ f → pair x z ∈ f → y = z) ∧
  (∀ y ∈ b, ∀ x ∈ a, ∀ z ∈ a, pair x y ∈ f → pair z y ∈ f → x = z)

def Initial (M a : Z) := a.IsOrdinal ∧ ∀ b ∈ a, ¬ ∃ f ∈ M, Bij b a f

theorem bijDef (a b f : Fin n) :
    Represented (fun _ e => Bij (e a) (e b) (e f)) := by
  unfold Bij
  apply both
  · apply allIn
    apply existsIn
    apply pairMem
  apply both
  · apply allIn
    apply existsIn
    apply pairMem
  apply both <;> (apply allIn; apply allIn; apply allIn; apply arr; · apply pairMem
                  apply arr; · apply pairMem
                  apply equal)

theorem initialDef (a : Fin n) : Represented (fun V e => Initial V (e a)) := by
  unfold Initial
  apply both
  · apply ordDef
  apply allIn
  apply no
  apply Represented.some
  apply bijDef

end Series
end IU1084.Bridge
end

/- WellOrder.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (FullZFC Covers)
open IU1083.FO IU1083.FO.Represented
namespace Series
variable {a b c f g i j k t u v w x y z : Z} {n : ℕ}

def First (f x t : Z) := pair x t ∈ f ∧ ∀ j ∈ t, pair x j ∉ f

def Key : Rule := fun _ a b f t => t ∈ b ∧ ∃ x ∈ a, First f x t

theorem firstDef (f x t : Fin n) : Represented (fun _ e => First (e f) (e x) (e t)) := by
  unfold First
  apply both
  · apply pairMem
  apply allIn
  apply no
  apply pairMem

theorem keyDef : Described Key := by
  intro m a b f t
  unfold Key
  apply both
  · apply member
  apply existsIn
  apply firstDef

theorem firstExists (o : b.IsOrdinal) (r : Covers a b f) (hx : x ∈ a) :
    ∃ t ∈ b, First f x t := by
  let S := {t : Z | t ∈ b ∧ pair x t ∈ f}
  obtain ⟨t,⟨ht,e⟩,l⟩ := mem_wf.has_min S (r.onto _ hx)
  exact ⟨_,ht,e,fun j hj he => l j ⟨o.mem_trans hj ht,he⟩ hj⟩

theorem First.unique (o : t.IsOrdinal) (q : u.IsOrdinal) (ht : First f x t)
    (hu : First f x u) : t = u := by
  rcases o.mem_trichotomous q with k|k|k
  · exact (hu.2 t k ht.1).elim
  · exact k
  · exact (ht.2 u k hu.1).elim

theorem wellOrder (H : FullZFC M) (ma : a ∈ M) :
    ∃ i ∈ M, i.IsOrdinal ∧ ∃ g ∈ M, Bij a i g := by
  obtain ⟨b,mb,ob,f,mf,r⟩ := H.choice _ ma
  have C : Context Key M a b f := ⟨H,ma,mb,mf,keyDef⟩
  obtain ⟨i,mi,oi,F,mF,tr,all,onto⟩ := C.bounded mb ob (fun _ p => p.1)
  let T := fun x j => ∃ t ∈ b, First f x t ∧ pair j t ∈ F
  have d : Represented (fun _ (e : IU1083.FO.Env 5) =>
      ∃ t ∈ e 2, First (e 3) (e 0) t ∧ pair (e 1) t ∈ e 4) := by
    apply existsIn
    apply both
    · apply firstDef
    · apply pairMem
  let G := pairSep T a i
  have mG : G ∈ M := full_use H d.pairs _ (((nilIn.push mF).push mf).push mb) _ ma _ mi
  refine ⟨i,mi,oi,G,mG,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨t,ht,q⟩ := firstExists ob r hx
    obtain ⟨j,hj,e⟩ := onto _ (ob.mem ht) ⟨ht,_,hx,q⟩
    exact ⟨j,hj,pairSep_iff.mpr ⟨hx,hj,_,ht,q,tr.entry.mpr ⟨hj,e⟩⟩⟩
  · intro j hj
    obtain ⟨t,_,e⟩ := all _ hj
    obtain ⟨ht,x,hx,q⟩ := e.info.2.2
    exact ⟨x,hx,pairSep_iff.mpr ⟨hx,hj,_,ht,q,tr.entry.mpr ⟨hj,e⟩⟩⟩
  · intro x _ j hj k hk e s
    obtain ⟨t,ht,q,u⟩ := (pairSep_iff.mp e).2.2
    obtain ⟨v,hv,w,z⟩ := (pairSep_iff.mp s).2.2
    obtain rfl := q.unique (ob.mem ht) (ob.mem hv) w
    exact At.inj (oi.mem hj) (oi.mem hk) (tr.entry.mp u).2 (tr.entry.mp z).2
  · intro j _ x hx y hy e s
    obtain ⟨t,ht,q,u⟩ := (pairSep_iff.mp e).2.2
    obtain ⟨v,_,w,z⟩ := (pairSep_iff.mp s).2.2
    obtain rfl := (tr.entry.mp u).2.unique (tr.entry.mp z).2
    exact r.single x hx y hy _ ht q.1 w.1

end Series
end IU1084.Bridge
end

/- InitialOrdinals.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (FullZFC Covers)
open IU1083.FO IU1083.FO.Represented
namespace Series
variable {a b c f g i j k t u v w x y z : Z} {n : ℕ}

theorem pullCover (H : FullZFC M) (ma : a ∈ M) (mb : b ∈ M) (mc : c ∈ M)
    (mf : f ∈ M) (mg : g ∈ M) (u : Covers a b f) (v : Bij c b g) :
    ∃ r ∈ M, Covers a c r := by
  let R := fun x j => ∃ y ∈ b, pair x y ∈ f ∧ pair j y ∈ g
  have d : Represented (fun _ (e : IU1083.FO.Env 5) =>
      ∃ y ∈ e 2, pair (e 0) y ∈ e 3 ∧ pair (e 1) y ∈ e 4) := by
    apply existsIn
    apply both <;> apply pairMem
  have mr : pairSep R a c ∈ M :=
    full_use H d.pairs _ (((nilIn.push mg).push mf).push mb) _ ma _ mc
  refine ⟨_,mr,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,e⟩ := u.onto _ hx
    obtain ⟨j,hj,t⟩ := v.2.1 _ hi
    exact ⟨_,hj,pairSep_iff.mpr ⟨hx,hj,_,hi,e,t⟩⟩
  · intro x hx z hz j hj e r
    obtain ⟨y,hy,p,q⟩ := (pairSep_iff.mp e).2.2
    obtain ⟨w,hw,s,t⟩ := (pairSep_iff.mp r).2.2
    obtain rfl := v.2.2.1 _ hj _ hy _ hw q t
    exact u.single x hx z hz _ hy p s

theorem initialCover (H : FullZFC M) (ma : a ∈ M) :
    ∃ b ∈ M, Initial M b ∧ ∃ f ∈ M, Covers a b f := by
  let S := {b : Z | b ∈ M ∧ b.IsOrdinal ∧ ∃ f ∈ M, Covers a b f}
  obtain ⟨b,⟨mb,ob,f,mf,h⟩,minimal⟩ := mem_wf.has_min S (H.choice a ma)
  refine ⟨_,mb,⟨ob,?_⟩,_,mf,h⟩
  rintro c hc ⟨g,mg,v⟩
  have mc := H.trans.mem_trans hc mb
  exact minimal c ⟨mc,ob.mem hc,pullCover H ma mb mc mf mg h v⟩ hc

theorem above (H : FullZFC M) (mt : t ∈ M) (ot : t.IsOrdinal) :
    ∃ b ∈ M, Initial M b ∧ t ∈ b := by
  obtain ⟨p,mp,hp⟩ := H.power _ mt
  obtain ⟨b,mb,hb,f,mf,r⟩ := initialCover H mp
  refine ⟨b,mb,hb,?_⟩
  by_contra hn
  have k := (ot.notMem_iff_subset hb.1).mp hn
  let D := t.sep fun i => ∃ y ∈ p, pair y i ∈ f ∧ i ∉ y
  have d : Represented (fun _ (e : IU1083.FO.Env 3) =>
      ∃ y ∈ e 1, pair y (e 0) ∈ e 2 ∧ e 0 ∉ y) := by
    apply existsIn
    apply both
    · apply pairMem
    · apply no
      apply member
  have md : D ∈ M := full_use H d.sep _ ((nilIn.push mf).push mp) _ mt
  have dp : D ∈ p := (hp _ md).mpr sep_subset
  obtain ⟨i,hi,e⟩ := r.onto D dp
  have h : i ∉ D := by
    intro he
    obtain ⟨y,hy,s,w⟩ := (mem_sep.mp he).2
    obtain rfl := r.single _ hy _ dp _ hi s e
    exact w he
  exact h (mem_sep.mpr ⟨k hi,D,dp,e,h⟩)

theorem omega_ord : (ZFSet.omega : Z).IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isOrdinal]
  constructor
  · intro x hx y hy
    obtain ⟨i,rfl⟩ := (omega_iff _).mp hx
    obtain ⟨j,_,rfl⟩ := Text.in_nat hy
    exact nat_omega j
  · intro x hx
    obtain ⟨i,rfl⟩ := (omega_iff _).mp hx
    exact isOrdinal_toZFSet _

def Infin : Rule := fun M w _ _ y => Initial M y ∧ (y = w ∨ w ∈ y)

theorem infinDef : Described Infin := by
  intro n w b c y
  unfold Infin
  apply both
  · apply initialDef
  · apply either
    · apply equal
    · apply member

abbrev Aleph (M i y : Z) := At Infin M ZFSet.omega ZFSet.omega ZFSet.omega i y

theorem cardContext (H : FullZFC M) :
    Context Infin M ZFSet.omega ZFSet.omega ZFSet.omega :=
  ⟨H,H.infinity,H.infinity,H.infinity,infinDef⟩

theorem aleph (H : FullZFC M) (mi : i ∈ M) (oi : i.IsOrdinal) :
    ∃ y ∈ M, Aleph M i y := by
  apply (cardContext H).unbounded _ mi oi
  intro t mt ot
  rcases omega_ord.mem_or_subset ot with e|e
  · obtain ⟨y,my,q,hy⟩ := above H mt ot
    exact ⟨_,my,q.1,⟨q,.inr (q.1.mem_trans e hy)⟩,hy⟩
  · obtain ⟨y,my,q,hy⟩ := above H H.infinity omega_ord
    exact ⟨_,my,q.1,⟨q,.inr hy⟩,ot.mem_of_subset_of_mem q.1 e hy⟩

def Next (M x y : Z) :=
  Initial M y ∧ x ∈ y ∧ ∀ z ∈ M, Initial M z → x ∈ z → y = z ∨ y ∈ z

theorem next (H : FullZFC M) (mx : x ∈ M) (ox : x.IsOrdinal) : ∃ y ∈ M, Next M x y := by
  let S := {y : Z | y ∈ M ∧ Initial M y ∧ x ∈ y}
  obtain ⟨y,⟨my,iy,hy⟩,k⟩ := mem_wf.has_min S (above H mx ox)
  refine ⟨y,my,iy,hy,?_⟩
  intro z mz iz hz
  rcases iy.1.mem_trichotomous iz.1 with e|e|e
  · exact .inr e
  · exact .inl e
  · exact (k _ ⟨mz,iz,hz⟩ e).elim

end Series
end IU1084.Bridge
end

/- NominalGraphs.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (FullZFC)
open IU1083.FO IU1083.FO.Represented
namespace Nominal
open Series
variable (z : Forcing.ZF N) (i j k : ↥N)
variable {a b f : ↥N}

theorem ordinal (a : ↥N) : (z.sets i j k).Ordinal a ↔ a.val.IsOrdinal := by
  rw [isOrdinal_iff_forall_mem_isTransitive]
  have tr (t : ↥N) : (z.sets i j k).isTrans t ↔ t.val.IsTransitive := by
    constructor
    · intro e x hx y hy
      have mx := z.trans.mem_trans hx t.property
      exact e ⟨_,mx⟩ hx ⟨_,z.trans.mem_trans hy mx⟩ hy
    · intro h x hx y hy
      exact h.mem_trans hy hx
  constructor
  · intro h
    refine ⟨(tr a).mp h.1,fun x hx => ?_⟩
    let t : ↥N := ⟨_,z.trans.mem_trans hx a.property⟩
    exact (tr t).mp (h.2.1 t hx)
  · rintro ⟨ha,h⟩
    have oa := isOrdinal_iff_forall_mem_isTransitive.mpr ⟨ha,h⟩
    refine ⟨(tr a).mpr ha,fun x hx => (tr x).mpr (h _ hx),?_⟩
    intro x y hx hy
    rcases (oa.mem hx).mem_trichotomous (oa.mem hy) with e|e|e
    · exact .inr (.inl e)
    · exact .inl (Subtype.ext e)
    · exact .inr (.inr e)

theorem read (h : (z.sets i j k).Map f a b) {x : ↥N} (hx : x.val ∈ a.val) :
    (z.app f x).val ∈ b.val ∧ pair x.val (z.app f x).val ∈ f.val := by
  have r := h.2 x hx
  change _ ∧ ((z.sets i j k).ordered x (z.app f x) : ↥N).val ∈ f.val at r
  rw [z.ord_pair] at r
  exact r

theorem value (h : (z.sets i j k).Map f a b) (x : ↥N) {y : Z}
    (e : pair x.val y ∈ f.val) : (z.app f x).val = y := by
  obtain ⟨u,_,he⟩ := h.1 ⟨_,z.trans.mem_trans e f.property⟩ e
  have hh := congrArg (fun t : ↥N => t.val) he
  change pair x.val y = ((z.sets i j k).ordered u (z.app f u) : ↥N).val at hh
  rw [z.ord_pair i j k u (z.app f u)] at hh
  obtain ⟨eq,q⟩ := pair_inj.mp hh
  obtain rfl : x = u := Subtype.ext eq
  exact q.symm

theorem mapOf
    (entries : ∀ e ∈ f.val, ∃ x ∈ a.val, ∃ y ∈ b.val, e = pair x y)
    (total : ∀ x ∈ a.val, ∃ y ∈ b.val, pair x y ∈ f.val)
    (single : ∀ x ∈ a.val, ∀ y ∈ b.val, ∀ t ∈ b.val,
      pair x y ∈ f.val → pair x t ∈ f.val → y = t) :
    (z.sets i j k).Map f a b := by
  have inB {x y : Z} (he : pair x y ∈ f.val) : y ∈ b.val := by
    obtain ⟨_,_,_,hy,e⟩ := entries _ he
    rwa [(pair_inj.mp e).2]
  have q (x : ↥N) (hx : x.val ∈ a.val) :
      (z.app f x).val ∈ b.val ∧ pair x.val (z.app f x).val ∈ f.val := by
    obtain ⟨y,hy,e⟩ := total _ hx
    have H : ∃ t : ↥N, pair x.val t.val ∈ f.val :=
      ⟨⟨_,z.trans.mem_trans hy b.property⟩,e⟩
    unfold Forcing.ZF.app
    rw [dite_eq_left H]
    exact ⟨inB H.choose_spec,H.choose_spec⟩
  constructor
  · intro t ht
    obtain ⟨x,hx,y,hy,e⟩ := entries _ ht
    let w : ↥N := ⟨_,z.trans.mem_trans hx a.property⟩
    have r := q w hx
    have v := single _ hx _ hy _ r.1 (e ▸ ht) r.2
    refine ⟨w,hx,Subtype.ext ?_⟩
    exact e.trans ((congrArg (pair x) v).trans (z.ord_pair i j k w (z.app f w)).symm)
  · intro x hx
    refine ⟨(q x hx).1,?_⟩
    change ((z.sets i j k).ordered x (z.app f x) : ↥N).val ∈ f.val
    rw [z.ord_pair i j k x (z.app f x)]
    exact (q x hx).2

theorem bijOf (h : (z.sets i j k).Equinum a b) : ∃ g ∈ N, Bij a.val b.val g := by
  obtain ⟨g,mg,inj,surj⟩ := h
  let g' : ↥N := g
  refine ⟨_,g'.property,?_,?_,?_,?_⟩
  · intro x hx
    have r := read z i j k mg (x := ⟨_,z.trans.mem_trans hx a.property⟩) hx
    exact ⟨_,r⟩
  · intro y hy
    let y' : ↥N := ⟨_,z.trans.mem_trans hy b.property⟩
    obtain ⟨x,hx,e⟩ := surj y' hy
    have u := (read z i j k mg hx).2
    change z.app g' x = y' at e
    change pair (x : ↥N).val (z.app g' x).val ∈ g'.val at u
    rw [e] at u
    exact ⟨_,hx,u⟩
  · intro x hx y _ t _ e u
    let x' : ↥N := ⟨_,z.trans.mem_trans hx a.property⟩
    exact (value z i j k mg x' e).symm.trans (value z i j k mg x' u)
  · intro y _ x hx t ht e u
    let x' : ↥N := ⟨_,z.trans.mem_trans hx a.property⟩
    let t' : ↥N := ⟨_,z.trans.mem_trans ht a.property⟩
    exact congrArg (fun r : ↥N => r.val) (inj x' t' hx ht
      (Subtype.ext ((value z i j k mg x' e).trans (value z i j k mg t' u).symm)))

theorem equinum (H : FullZFC N) {g : Z} (mg : g ∈ N) (q : Bij a.val b.val g) :
    (z.sets i j k).Equinum a b := by
  let T := pairSep (fun x y => pair x y ∈ g) a.val b.val
  have mt : T ∈ N := full_use H (pairMem (n:=3) 0 1 2).pairs _ (nilIn.push mg)
    _ a.property _ b.property
  let t : ↥N := ⟨_,mt⟩
  have h : (z.sets i j k).Map t a b := by
    apply mapOf
    · intro e he
      obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp he
      exact ⟨_,hx,_,hy,rfl⟩
    · intro x hx
      obtain ⟨y,hy,hy'⟩ := q.1 _ hx
      exact ⟨_,hy,pairSep_iff.mpr ⟨hx,hy,hy'⟩⟩
    · intro x hx y hy w hw e u
      exact q.2.2.1 _ hx _ hy _ hw (pairSep_iff.mp e).2.2 (pairSep_iff.mp u).2.2
  refine ⟨t,h,?_,?_⟩
  · intro x y hx hy e
    obtain ⟨hr,r⟩ := read z i j k h hx
    have s := (read z i j k h hy).2
    change z.app t x = z.app t y at e
    rw [← e] at s
    exact Subtype.ext (q.2.2.2 _ hr _ hx _ hy (pairSep_iff.mp r).2.2 (pairSep_iff.mp s).2.2)
  · intro y hy
    obtain ⟨x,hx,e⟩ := q.2.1 _ hy
    let v : ↥N := ⟨_,z.trans.mem_trans hx a.property⟩
    exact ⟨v,hx,Subtype.ext (value z i j k h v (pairSep_iff.mpr ⟨hx,hy,e⟩))⟩

end Nominal
end IU1084.Bridge
end

/- NamedCardinals.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open IU1083 (FullZFC)
open IU1083.FO IU1083.FO.Represented
namespace Nominal
open Series
variable (z : Forcing.ZF N) (i j k : ↥N)
variable {a b f : ↥N}

theorem card (H : FullZFC N) (a : ↥N) :
    (z.sets i j k).Card a ↔ Initial N a.val := by
  constructor
  · intro h
    refine ⟨(ordinal z i j k a).mp h.1,?_⟩
    rintro b hb ⟨g,mg,bij⟩
    exact h.2 ⟨_,z.trans.mem_trans hb a.property⟩ hb (equinum z i j k H mg bij)
  · intro h
    exact ⟨(ordinal z i j k a).mpr h.1,fun b hb r =>
      h.2 _ hb (bijOf z i j k (a := b) (b := a) r)⟩

theorem infinite (H : FullZFC N) (a : ↥N) :
    (z.sets i j k).InfiniteCard a ↔
      Infin N ZFSet.omega ZFSet.omega ZFSet.omega a.val :=
  and_congr (card z i j k H a)
    (or_congr (Subtype.ext_iff (a1 := a) (a2 := ⟨_,z.infinity⟩)) Iff.rfl)

theorem nextCard (H : FullZFC N) (r : Series.Next N a.val b.val) :
    (z.sets i j k).Next a b := by
  refine ⟨(card z i j k H b).mpr r.1,r.2.1,?_⟩
  intro c hc e
  exact (r.2.2 _ (c : ↥N).property ((card z i j k H c).mp hc) e).imp Subtype.ext id

theorem alephIndex (H : FullZFC N) (oa : a.val.IsOrdinal) (e : Aleph N a.val b.val) :
    (z.sets i j k).IsAleph a b := by
  have all : Ready Infin N ZFSet.omega ZFSet.omega ZFSet.omega a.val := by
    intro x hx
    obtain ⟨u,_,r⟩ := e.prior hx
    exact ⟨_,r.info.1,r⟩
  obtain ⟨g,mg,t⟩ := (cardContext H).bundle a.property all
  let G : ↥N := ⟨g,mg⟩
  have m : (z.sets i j k).Map G a b := by
    apply mapOf
    · intro q hq
      obtain ⟨x,hx,v,_,r,rfl⟩ := (t _).mp hq
      exact ⟨_,hx,_,e.lt hx r,rfl⟩
    · intro x hx
      obtain ⟨v,hv,r⟩ := e.prior hx
      exact ⟨_,hv,t.entry.mpr ⟨hx,r⟩⟩
    · intro _ _ _ _ _ _ u v
      exact (t.entry.mp u).2.unique (t.entry.mp v).2
  have get (x : ↥N) (hx : x.val ∈ a.val) : Aleph N x.val (z.app G x).val :=
    (t.entry.mp (read z i j k m hx).2).2
  refine ⟨(infinite z i j k H b).mpr e.info.2.2,G,m,?_,?_⟩
  · intro x y hx hy
    have u := get x hx
    have v := get y hy
    constructor
    · exact fun l => v.lt l u
    · intro l
      obtain ⟨r,hr,w⟩ := v.cofinal (oa.mem hy) l u.info.2.2
      have E := At.inj (oa.mem hx) ((oa.mem hy).mem hr) u w
      change (x : ↥N).val ∈ (y : ↥N).val
      rwa [E]
  · intro c
    constructor
    · rintro ⟨hc,ic⟩
      obtain ⟨x,hx,r⟩ := e.cofinal oa hc ((infinite z i j k H c).mp ic)
      let x' : ↥N := ⟨_,z.trans.mem_trans hx a.property⟩
      exact ⟨x',hx,Subtype.ext ((get x' hx).unique r)⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨(read z i j k m hx).1,(infinite z i j k H _).mpr (get x hx).info.2.2⟩

theorem witnesses (H : FullZFC N) : z.OrdinalWitnesses := by
  obtain ⟨p,mp,hp⟩ := Series.next H H.infinity omega_ord
  obtain ⟨q,mq,hq⟩ := Series.next H mp hp.1.1
  obtain ⟨u,mu,hu⟩ := aleph H mp hp.1.1
  let s : ↥N := ⟨p,mp⟩
  let t : ↥N := ⟨q,mq⟩
  let v : ↥N := ⟨u,mu⟩
  let w : ↥N := ⟨_,z.infinity⟩
  refine ⟨s,t,v,?_,nextCard z s t v (a:=w) (b:=s) H hp,nextCard z s t v (a:=s) (b:=t) H hq,
    alephIndex z s t v (a:=s) (b:=v) H hp.1.1 hu⟩
  intro a
  obtain ⟨b,mb,ob,f,mf,r⟩ := wellOrder H (a : ↥N).property
  let b' : ↥N := ⟨_,mb⟩
  exact ⟨b',(ordinal z s t v b').mpr ob,equinum z s t v (a:=a) (b:=b') H mf r⟩

end Nominal

theorem stageOrdinals : StageOrdinals :=
  fun h S _ hx => Nominal.witnesses (Forcing.zf h S.P (S.generic hx)) (updated_full h S hx)

theorem randomPreservation : Preservation := preservation stageOrdinals

end IU1084.Bridge
end

/- StageAlgebra.lean -/
/-! The null ideal, order and internal joins use the same raw codes.
Completeness here quantifies over every family belonging to the model.
The upper bounds used to test leastness can even be external. -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
open MeasureTheory Filter

theorem analysis (h : Ground M) : IU1083.Analysis M :=
  IU1083.FO.analysis_of_ctm (ctm h)
    (IU1083.FO.full_use (full h) IU1083.FO.codes)
    (IU1083.FO.full_use (full h) IU1083.FO.GroundTrace.traces)

theorem agreement (h : Ground M) : IU1083.Price.Agreement M :=
  IU1083.FO.full_use (full h) IU1083.FO.GroundTrace.agreement

theorem stage_order (h : Ground M) (S : RandomModel M) :
    S.P.carrier = IU1083.Price.carrier M ∧ S.P.orderCode = IU1083.Price.relation M := by
  rw [stage_eq (fixed h) S]
  exact ⟨(IU1083.Price.carrier_eq (analysis h).codes).symm,
    (IU1083.Price.relation_eq (analysis h).codes (fun _ _ => S.meet_mem)
      (fun _ => S.neg_mem)).symm⟩

theorem joins (h : Ground M) (S : RandomModel M) {D : Z} (hd : D ∈ M) :
    ∃ a : Code, a.raw ∈ M ∧
      (∀ b : Code, b.raw ∈ D → fairHaar (b.denote \ a.denote) = 0) ∧
      (∀ U : Set Cantor, (∀ b : Code, b.raw ∈ D → fairHaar (b.denote \ U) = 0) →
        fairHaar (a.denote \ U) = 0) ∧
      ∀ x ∈ R M, x ∈ a.denote ↔ ∃ b : Code, b.raw ∈ D ∧ x ∈ b.denote := by
  obtain ⟨c,hc,q⟩ := S.row_joins (h.chk.toGroundBase.prod h.infinity hd)
  have d (p : S.P.Conditions) :
      pair (nat 0) p.val ∈ prod ZFSet.omega D ↔ (S.rep p).raw ∈ D := by
    rw [pair_mem_prod,S.raw]
    exact and_iff_right (nat_omega _)
  have select (b : Code) (hb : b.raw ∈ D) (hp : fairHaar b.denote ≠ 0) :
      ∃ p, S.rep p = b ∧ pair (nat 0) p.val ∈ prod ZFSet.omega D := by
    obtain ⟨p,rfl⟩ := S.all b (h.transitive.mem_trans hb hd) hp
    exact ⟨p,rfl,(d p).mpr hb⟩
  have read (x : Cantor) (hx : x ∈ R M) :
      x ∈ (c 0).denote ↔ ∃ b : Code, b.raw ∈ D ∧ x ∈ b.denote := by
    rw [(q 0).2 _ hx]
    constructor
    · rintro ⟨p,hp,e⟩
      exact ⟨_,(d p).mp e,hp⟩
    · rintro ⟨b,hb,hx'⟩
      obtain ⟨p,rfl,hp⟩ := select b hb (fun he => hx _ (h.transitive.mem_trans hb hd) he hx')
      exact ⟨p,hx',hp⟩
  refine ⟨c 0,S.graph_mem hc 0,?_,?_,read⟩
  · intro b hb
    by_cases hp : fairHaar b.denote = 0
    · exact measure_mono_null Set.sdiff_subset hp
    obtain ⟨p,rfl,t⟩ := select b hb hp
    exact (q 0).1 p t
  · intro U hu
    let := h.count
    let : Countable S.P.Conditions := countable_conditions S.P
    have e : ∀ᵐ x ∂fairHaar, ∀ p : S.P.Conditions, p ∈ S.G x → (S.rep p).raw ∈ D → x ∈ U := by
      apply ae_all_iff.mpr
      intro p
      by_cases hp : (S.rep p).raw ∈ D
      · filter_upwards [ae_le_set.mpr (hu _ hp)] with x hx
        exact fun hm _ => hx hm
      · exact Eventually.of_forall fun _ _ t => (hp t).elim
    apply ae_le_set.mp
    filter_upwards [R_ae M h.count,e] with x hx hx'
    intro hx''
    obtain ⟨p,hp,t⟩ := ((q 0).2 x hx).mp hx''
    exact hx' p hp ((d p).mp t)

theorem updated_readback (h : Ground M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M)
    {a : Code} (ha : a.raw ∈ M) :
    IU1083.Price.mass M a = IU1083.Price.mass (S.ext x) a ∧
      ∃ T ∈ S.ext x, ∀ y : Cantor, real y ∈ S.ext x → (real y ∈ T ↔ y ∈ a.denote) := by
  have g := h.extension randomPreservation S hx
  obtain ⟨e,t⟩ := agreement g a (S.ground_subset hx ha)
  exact ⟨(agreement h a ha).1.trans e.symm,t⟩

theorem updated_stage (h : Ground M) (S : RandomModel M) {x : Cantor} (hx : x ∈ R M) :
    Ground (S.ext x) ∧ IU1083.Analysis (S.ext x) ∧ IU1083.Price.Agreement (S.ext x) :=
  let g := h.extension randomPreservation S hx
  ⟨g,analysis g,agreement g⟩

end IU1084.Bridge
end

/- TwoPorts.lean -/
noncomputable section
namespace IU1084.Bridge
open IU1082 IUActualGroundForcing ZFSet IU16410
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical
variable {M N : Z}
variable {A B : Z}

theorem tables : Tables := measureTables measures symmetry
theorem laws : LawInputs := Laws.lawInputs measures symmetry randomPreservation

abbrev stage (h : Ground M) : RandomModel M := h.stage tables

def One (h : Ground M) (A : Z) :=
  A = M ∨ ∃ x ∈ R M, A = (stage h).ext x

theorem One.ground {h : Ground M} (a : One h A) : Ground A :=
  IU1084.One.ground (t := tables) (h := h) a randomPreservation

theorem One.iff_stage (h : Ground M) (S : RandomModel M) :
    One h A ↔ A = M ∨ ∃ x ∈ R M, A = S.ext x := by
  rw [S.unique (stage h)]
  rfl

theorem intermediate {h : Ground M} (a : One h A) (b : One h B) (sub : A ⊆ B) :
    One a.ground B :=
  IU1084.intermediate (t := tables) (h := h)
    (Laws.distributionInputs measures symmetry stageOrdinals) randomPreservation a b sub

theorem noCohen {h : Ground M} (a : One h A) {y : Cantor} (hy : real y ∈ A) :
    ¬ CohenOver M y :=
  Narrow.in_one h tables (pull_codes tables symmetry) Words.allTables a hy

/-- Only the two protected poset calculations remain as parameters.
The downstream proof is the unchanged scoped theorem. -/
theorem reverse_inclusion_with_protected_inputs
    (cover : UpdatedNullSections) (op : OldProduct)
    {M A B : ZFSet.{0}} (hM : Ground M) (hA : One hM A) (hB : One hM B) :
    let S := stage hA.ground
    let T := stage hB.ground
    let W := ∃ f : IU1082.R A → IU1082.R B, IU1082.Weak S T f
    let D := ∃ f : IU1082.R A → IU1082.R B,
      Measurable f ∧ ∀ x y, S.E x.val y.val ↔ T.E (f x).val (f y).val
    (W ↔ D) ∧ (D ↔ B ⊆ A) :=
  reverse_inclusion_over_one_random_ground_scoped measures stageOrdinals symmetry finite
    laws Words.allTables cover op hM hA hB

end IU1084.Bridge
end
