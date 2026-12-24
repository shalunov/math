import PrintedRawComparisons842Aggregate
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open Set Function Filter MeasureTheory Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (fairHaar)
open scoped ENNReal Topology
namespace InvariantsUniversality.Chapter8.ClassHitTests
noncomputable section

def horizontal {X : Type*} (V : Set (Tape×X)) (t : X) : Set Tape := {r | (r,t)∈V}
def vertical {X : Type*} (V : Set (Tape×X)) (r : Tape) : Set X := {t | (r,t)∈V}

def budget (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞)^(n+1)

structure RawHitTest where
  levels : ℕ→Set (Tape×Tape)
  open_levels : ∀ n,IsOpen (levels n)
  budget_levels : ∀ n t, fairHaar (horizontal (levels n) t)≤budget n

def RawHitTest.carrier (N : RawHitTest) : Set (Tape×Tape) := ⋂ n,N.levels n

def NoRawHit {Y : Type*} (q : Tape→QuotientCarrier Y) (τ : Measure (QuotientCarrier Y)) : Prop :=
  ∀ N : RawHitTest,∀ᵐ r ∂fairHaar,τ (q '' vertical N.carrier r)=0

def ClassSmall {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) (B : Set Tape) : Prop := τ (q '' B)=0

theorem classSmall_mono {Y : Type*} {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {B D : Set Tape}
    (h : ClassSmall q τ D) (hle : B⊆D) : ClassSmall q τ B :=
  le_antisymm ((measure_mono (image_mono hle)).trans h.le) bot_le

theorem classSmall_iUnion {Y ι : Type*} [Countable ι] {q : Tape→QuotientCarrier Y}
    {τ : Measure (QuotientCarrier Y)} {B : ι→Set Tape}
    (h : ∀ i,ClassSmall q τ (B i)) : ClassSmall q τ (⋃ i,B i) := by
  unfold ClassSmall at *
  rw [image_iUnion]
  exact measure_iUnion_null h

theorem rawCylinder_open (p : Word) : IsOpen (rawCylinder p) := by
  rw [rawCylinder_eq]
  refine isOpen_iInter_of_finite (fun i=>?_)
  change IsOpen ((fun x : Tape=>x i.val) ⁻¹' ({p[i.val]} : Set Bool))
  exact (isOpen_discrete _).preimage (continuous_apply i.val)

theorem rawCylinder_at (x : Tape) (n : ℕ) :
    rawCylinder (tapePrefix x n)=PiNat.cylinder x n := by
  have ep (y : Tape) : tapePrefix y n=tapePrefix x n ↔ ∀ j<n,y j=x j := by
    constructor
    · intro h j hj
      have i := congrArg (fun s : Word=>s[j]?) h
      have v (u : Tape) : (tapePrefix u n)[j]?=some (u j) := by
        rw [List.getElem?_eq_getElem (by rw [prefix_length]; exact hj)]
        simp only [tapePrefix,List.getElem_ofFn]
      simpa only [v,Option.some.injEq] using i
    · intro h
      refine List.ext_getElem (by simp only [prefix_length]) ?_
      intro j _ hj
      simp only [prefix_length] at hj
      simpa only [tapePrefix,List.getElem_ofFn] using h j hj
  ext y
  simp only [rawCylinder,mem_ofPred_eq,prefix_length,PiNat.mem_cylinder_iff]
  exact ep y

def rectangle (c : Word×Word) : Set (Tape×Tape) :=
  rawCylinder c.1 ×ˢ rawCylinder c.2

theorem rectangle_cover (V : Set (Tape×Tape)) (hV : IsOpen V) {z : Tape×Tape}
    (hz : z∈V) : ∃ p : Word×Word,z∈rectangle p ∧ rectangle p⊆V := by
  obtain ⟨U,W,ho,hu,hw,hm,hUW⟩ := mem_nhds_prod_iff'.mp (hV.mem_nhds hz)
  obtain ⟨m,_,hL⟩ := InvariantsUniversality.JPCube.exists_prefix ho hu 0
  obtain ⟨n,_,hR⟩ := InvariantsUniversality.JPCube.exists_prefix hw hm 0
  refine ⟨(tapePrefix z.1 m,tapePrefix z.2 n),?_⟩
  unfold rectangle
  simp only [rawCylinder_at]
  exact ⟨⟨PiNat.self_mem_cylinder _ _,PiNat.self_mem_cylinder _ _⟩,
    fun _ hu=>hUW ⟨hL hu.1,hR hu.2⟩⟩

def StableHorizontal (W : Set (Tape×Tape)) : Prop :=
  ∀ t,∃ U : Set Tape,IsOpen U ∧ t∈U ∧ ∀ s∈U,horizontal W s=horizontal W t

theorem stable_empty : StableHorizontal ∅ := fun _=>⟨univ,isOpen_univ,mem_univ _,fun _ _=>rfl⟩

theorem stable_rectangle (p : Word×Word) : StableHorizontal (rectangle p) := by
  intro t
  by_cases h : t∈rawCylinder p.2
  · refine ⟨rawCylinder p.2,rawCylinder_open _,h,?_⟩
    intro s hs
    ext r
    change r∈rawCylinder p.1 ∧ s∈rawCylinder p.2 ↔ r∈rawCylinder p.1 ∧ t∈rawCylinder p.2
    simp [h,hs]
  · refine ⟨(rawCylinder p.2)ᶜ,(rawCylinder_closed _).isOpen_compl,h,?_⟩
    intro s hs
    ext r
    change r∈rawCylinder p.1 ∧ s∈rawCylinder p.2 ↔ r∈rawCylinder p.1 ∧ t∈rawCylinder p.2
    simp [h,show s∉rawCylinder p.2 from hs]

theorem StableHorizontal.union {V W : Set (Tape×Tape)}
    (hV : StableHorizontal V) (hW : StableHorizontal W) : StableHorizontal (V∪W) := by
  intro t
  obtain ⟨A,oA,mA,a⟩ := hV t
  obtain ⟨B,oB,mB,b⟩ := hW t
  refine ⟨A∩B,oA.inter oB,⟨mA,mB⟩,?_⟩
  intro s hs
  have e (x) : horizontal (V∪W) x=horizontal V x∪horizontal W x := rfl
  rw [e,e,a s hs.1,b s hs.2]

def finiteCover (F : ℕ→Set (Tape×Tape)) : ℕ→Set (Tape×Tape)
  | 0 => ∅
  | n+1 => finiteCover F n∪F n

theorem finiteCover_mono (F : ℕ→Set (Tape×Tape)) : Monotone (finiteCover F) :=
  monotone_nat_of_le_succ (fun _=>subset_union_left)

theorem finiteCover_union (F : ℕ→Set (Tape×Tape)) :
    (⋃ n,finiteCover F n)=(⋃ n,F n) := by
  refine Subset.antisymm (iUnion_subset ?_) (iUnion_subset ?_)
  · intro n
    induction n with
    | zero => exact empty_subset _
    | succ n ih => exact union_subset ih (subset_iUnion F n)
  · intro n
    exact (show F n⊆finiteCover F (n+1) from subset_union_right).trans
      (subset_iUnion _ (n+1))

theorem open_cover_finite_levels (V : Set (Tape×Tape)) (hV : IsOpen V) :
    ∃ F : ℕ→Set (Tape×Tape),Monotone F ∧ (∀ n,IsOpen (F n) ∧ StableHorizontal (F n))
      ∧ (⋃ n,F n)=V := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (Word×Word)
  let G (n : ℕ) := if rectangle (e n)⊆V then rectangle (e n) else ∅
  have hG (n) : IsOpen (G n) ∧ StableHorizontal (G n) := by
    by_cases h : rectangle (e n)⊆V
    · simp only [G,ite_eq_left h]
      exact ⟨(rawCylinder_open _).prod (rawCylinder_open _),stable_rectangle _⟩
    · simp only [G,ite_eq_right h]
      exact ⟨isOpen_empty,stable_empty⟩
  refine ⟨finiteCover G,finiteCover_mono G,?_⟩
  constructor
  · intro n
    induction n with
    | zero => exact ⟨isOpen_empty,stable_empty⟩
    | succ n ih => exact ⟨ih.1.union (hG n).1,ih.2.union (hG n).2⟩
  · rw [finiteCover_union]
    apply Subset.antisymm (iUnion_subset ?_) ?_
    · intro n
      by_cases h : rectangle (e n)⊆V
      · simpa only [G,ite_eq_left h] using h
      · simpa only [G,ite_eq_right h] using (empty_subset V)
    · intro z hz
      obtain ⟨p,hp,hPV⟩ := rectangle_cover V hV hz
      obtain ⟨n,hn⟩ := he p
      subst p
      exact mem_iUnion.mpr ⟨n,by simpa only [G,ite_eq_left hPV]⟩

/-- The ambient open trim preserves exactly every already-budgeted vertical
parameter, not only a.e. parameters, even when used over non-Borel subspaces. -/
theorem trim_raw_open (V : Set (Tape×Tape)) (hV : IsOpen V) (b : ℝ≥0∞) :
    ∃ W⊆V,IsOpen W ∧ (∀ t,fairHaar (horizontal W t)≤b) ∧
      ∀ t,fairHaar (horizontal V t)≤b→horizontal W t=horizontal V t := by
  obtain ⟨F,hF,ho,hFV⟩ := open_cover_finite_levels V hV
  let score (n : ℕ) (t : Tape) := fairHaar (horizontal (F n) t)
  let G (n : ℕ) := {t : Tape | score n t≤b}
  have hG (n) : IsOpen (G n) := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨U,hU,hUt,h⟩ := (ho n).2 t
    refine mem_of_superset (hU.mem_nhds hUt) (fun s hs=>?_ )
    change score n s≤b
    unfold score
    rw [h s hs]
    exact ht
  let W := ⋃ n,F n∩Prod.snd ⁻¹' G n
  have hwv : W⊆V := by
    rw [←hFV]
    exact iUnion_mono (fun _=>inter_subset_left)
  have hw (t : Tape) :
      horizontal W t=⋃ i : {n : ℕ // score n t≤b},horizontal (F i.val) t := by
    ext r
    change (r,t)∈W ↔ _
    simp only [W,mem_iUnion,mem_inter_iff,mem_preimage,G,mem_ofPred_eq,horizontal]
    exact ⟨fun ⟨n,hn,hb⟩=>⟨⟨n,hb⟩,hn⟩,fun ⟨n,hn⟩=>⟨n.val,hn,n.property⟩⟩
  refine ⟨W,hwv,isOpen_iUnion (fun n=>(ho n).1.inter ((hG n).preimage continuous_snd)),?_,?_⟩
  · intro t
    rw [hw t]
    have d : Directed (· ⊆ ·) (fun i : {n : ℕ // score n t≤b}=>horizontal (F i.val) t) := by
      intro i j
      rcases le_total i.val j.val with le|le
      · exact ⟨j,fun r hr=>hF le hr,Subset.rfl⟩
      · exact ⟨i,Subset.rfl,fun r hr=>hF le hr⟩
    rw [d.measure_iUnion]
    exact iSup_le (fun i=>i.property)
  · intro t ht
    refine Subset.antisymm (fun r hr=>hwv hr) ?_
    intro r hr
    have h : (r,t)∈⋃ n,F n := hFV.symm ▸ hr
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    have hnV : F n⊆V := hFV ▸ subset_iUnion F n
    have hb : fairHaar (horizontal (F n) t)≤b :=
      (measure_mono (show horizontal (F n) t⊆horizontal V t from fun r hr=>hnV hr)).trans ht
    exact mem_iUnion.mpr ⟨n,hn,hb⟩

theorem extend_relative_raw_open {A : Set Tape} (V : Set (Tape×A))
    (hV : IsOpen V) (b : ℝ≥0∞) (hb : ∀ t,fairHaar (horizontal V t)≤b) :
    ∃ W : Set (Tape×Tape),IsOpen W ∧
      (∀ t,fairHaar (horizontal W t)≤b) ∧
      ∀ t : A,horizontal W t.val=horizontal V t := by
  have I : IsInducing (Prod.map (id : Tape→Tape) (Subtype.val : A→Tape)) :=
    IsInducing.id.prodMap IsInducing.subtypeVal
  obtain ⟨U,hU,e⟩ := I.isOpen_iff.mp hV
  have fibers (t : A) : horizontal U t.val=horizontal V t := by
    rw [←e]
    rfl
  obtain ⟨W,_,o,bounds,h⟩ := trim_raw_open U hU b
  exact ⟨W,o,bounds,fun t=>(h t.val (fibers t ▸ hb t)).trans (fibers t)⟩


/-- The literal group addition on the fair binary tape. -/
def rawXor (a b : Tape) : Tape := fun i=>if a i then !(b i) else b i

theorem rawXor_comm (a b : Tape) : rawXor a b=rawXor b a := by
  funext i
  unfold rawXor
  cases a i <;> cases b i <;> rfl

theorem rawXor_add_cancel (a b : Tape) : rawXor a (rawXor a b)=b := by
  funext i
  unfold rawXor
  cases a i <;> cases b i <;> rfl

theorem rawXor_translate_to (a b : Tape) : rawXor (rawXor a b) a=b := by
  rw [rawXor_comm (rawXor a b) a,rawXor_add_cancel]

theorem rawXor_cont : Continuous (fun z : Tape×Tape=>rawXor z.1 z.2) := by
  refine continuous_pi (fun i=>?_ )
  let f (w : Bool×Bool) : Bool := if w.1 then !w.2 else w.2
  have c₁ := (continuous_apply i : Continuous (fun x : Tape=>x i)).comp
    (continuous_fst : Continuous (fun x : Tape×Tape=>x.1))
  have c₂ := (continuous_apply i : Continuous (fun x : Tape=>x i)).comp
    (continuous_snd : Continuous (fun x : Tape×Tape=>x.2))
  exact (continuous_of_discreteTopology (f:=f)).comp (c₁.prodMk c₂)

theorem rawXor_translate_cont (a : Tape) : Continuous (rawXor a) :=
  rawXor_cont.comp (continuous_const.prodMk continuous_id)

theorem rawXor_homeomorph (a : Tape) :
    ∃ e : Tape≃ₜTape, (e : Tape→Tape)=rawXor a := by
  exact ⟨⟨⟨rawXor a,rawXor a,rawXor_add_cancel a,rawXor_add_cancel a⟩,
    rawXor_translate_cont a,rawXor_translate_cont a⟩,rfl⟩

theorem fairHaar_preimage_xor (a : Tape) {V : Set Tape} (hV : MeasurableSet V) :
    fairHaar ((rawXor a) ⁻¹' V)=fairHaar V := by
  rw [←Measure.map_apply (rawXor_translate_cont a).measurable hV]
  exact congrArg (fun ρ : Measure Tape=>ρ V) (InvariantsUniversality.JPCube.fairHaar_translate a)

theorem fairHaar_singleton_same (a b : Tape) : fairHaar {a}=fairHaar {b} := by
  have hpre : rawXor (rawXor a b) ⁻¹' {b}={a} := by
    ext x
    change rawXor (rawXor a b) x=b ↔ x=a
    constructor
    · intro h
      apply (show Injective (rawXor (rawXor a b)) from
        (show Involutive (rawXor (rawXor a b)) from rawXor_add_cancel _).injective)
      exact h.trans (rawXor_translate_to a b).symm
    · intro h
      rw [h]
      exact rawXor_translate_to a b
  rw [←hpre]
  exact fairHaar_preimage_xor _ (measurableSet_singleton _)

theorem fairHaar_atomless : NullSingletonClass fairHaar := by
  refine ⟨fun a=>?_⟩
  let u (n : ℕ) : Tape := fun k=>decide (n=k)
  have hi : Injective u := by
    intro i j h
    have he := congrFun h i
    simpa [u,eq_comm] using he
  have hd : Pairwise (Disjoint on (fun n=>({u n} : Set Tape))) := by
    intro i j ne
    exact disjoint_singleton.2 (fun e=>ne (hi e))
  by_contra hn
  apply measure_ne_top fairHaar (⋃ n,({u n} : Set Tape))
  rw [measure_iUnion hd (fun _=>measurableSet_singleton _)]
  exact (tsum_congr (fun n=>fairHaar_singleton_same (u n) a)).trans
    (ENNReal.tsum_const_eq_top_of_ne_zero hn)

theorem dense_open_budget (b : ℝ≥0∞) (hb : 0<b) :
    ∃ U : Set Tape,IsOpen U ∧ Dense U ∧ fairHaar U≤b := by
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  obtain ⟨D,hD,hDen⟩ := TopologicalSpace.exists_countable_dense Tape
  have hz := hD.measure_zero fairHaar
  obtain ⟨U,hDU,hU,hlt⟩ := D.exists_isOpen_lt_of_lt b (by rw [hz]; exact hb)
  exact ⟨U,hU,hDen.mono hDU,hlt.le⟩

theorem budget_pos (n : ℕ) : 0<budget n := by
  unfold budget
  rw [pos_iff_ne_zero]
  exact pow_ne_zero _ (by simp)

/-- A random translate of the complement of the tiny dense-open
intersection loses only a small set of actual classes. -/
theorem translate_gsmall {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) (hτ : NoRawHit q τ)
    {A : Set Tape} (f : A→Tape) (hf : Continuous f)
    (U : ℕ→Set Tape) (ho : ∀ n,IsOpen (U n)) (hb : ∀ n,fairHaar (U n)≤budget n) :
    ∃ r : Tape, ClassSmall q τ
      (Subtype.val '' {t : A | rawXor r (f t)∈⋂ n,U n}) := by
  let V (n) := (fun p : Tape×A=>rawXor (f p.2) p.1) ⁻¹' U n
  have hV (n) : IsOpen (V n) :=
    (ho n).preimage (rawXor_cont.comp ((hf.comp continuous_snd).prodMk continuous_fst))
  have budgetV (n) (t : A) : fairHaar (horizontal (V n) t)≤budget n := by
    change fairHaar ((rawXor (f t)) ⁻¹' U n)≤budget n
    rw [fairHaar_preimage_xor _ (ho n).measurableSet]
    exact hb n
  choose W hW hBW hE using fun n=>extend_relative_raw_open (V n) (hV n) (budget n) (budgetV n)
  let N : RawHitTest := ⟨W,hW,hBW⟩
  obtain ⟨r,hr⟩ := (hτ N).exists
  refine ⟨r,classSmall_mono hr ?_⟩
  rintro t ⟨a,ha,rfl⟩
  apply mem_iInter.mpr
  intro n
  have e := hE n a
  change r∈horizontal (W n) a.val
  rw [e]
  change rawXor (f a) r∈U n
  rw [rawXor_comm (f a) r]
  exact mem_iInter.mp ha n

abbrev Baire := ℕ→ℕ

def BaireEventuallyBelow (f h : Baire) : Prop := ∀ᶠ n in atTop,f n≤h n

def Escapes {A : Set Tape} (g : A→Baire) (h : Baire) (B : Set Baire) : Set Tape :=
  Subtype.val '' {t : A | g t∈B ∧ ¬BaireEventuallyBelow (g t) h}

def LargeRead {Y : Type*} (q : Tape→QuotientCarrier Y) (τ : Measure (QuotientCarrier Y))
    {A : Set Tape} (g : A→Baire) (B : Set Baire) : Prop :=
  ∀ h,¬ClassSmall q τ (Escapes g h B)

theorem countable_large_read {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) {A : Set Tape} (g : A→Baire) (B : ℕ→Set Baire)
    (large : LargeRead q τ g univ)
    (outside : ClassSmall q τ (Subtype.val '' {t : A | g t∉⋃ n,B n})) :
    ∃ n,LargeRead q τ g (B n) := by
  by_contra! h
  have h' (n) : ∃ d,ClassSmall q τ (Escapes g d (B n)) := by
    have hn := h n
    unfold LargeRead at hn
    push Not at hn
    exact hn
  choose d hd using h'
  let h (k : ℕ) : ℕ := (Finset.range (k+1)).sup (fun n=>d n k)
  apply large h
  refine classSmall_mono (classSmall_iUnion (B:=fun j : ℕ=>match j with
    | 0 => Subtype.val '' {t : A | g t∉⋃ n,B n}
    | n+1 => Escapes g (d n) (B n)) (fun j=>match j with
    | 0 => outside
    | n+1 => hd n)) ?_
  rintro t ⟨a,⟨_,hun⟩,rfl⟩
  by_cases hm : g a∈⋃ n,B n
  · obtain ⟨n,hn⟩ := mem_iUnion.mp hm
    refine mem_iUnion.mpr ⟨n+1,⟨a,⟨hn,?_⟩,rfl⟩⟩
    intro he
    apply hun
    filter_upwards [he,eventually_ge_atTop n] with k hk hn
    exact hk.trans (Finset.le_sup (f:=fun j=>d j k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
  · exact mem_iUnion.mpr ⟨0,⟨a,hm,rfl⟩⟩


abbrev NatWord := List ℕ

def natPrefix (x : Baire) (n : ℕ) : NatWord := List.ofFn (fun i : Fin n=>x i)

@[simp] theorem natPrefix_len (x : Baire) (n : ℕ) : (natPrefix x n).length=n := List.length_ofFn

theorem natPrefix_append (x : Baire) (n : ℕ) :
    natPrefix x (n+1)=natPrefix x n++[x n] := by
  unfold natPrefix
  rw [List.ofFn_succ',List.concat_eq_append]
  rfl

theorem natPrefix_last (x : Baire) (n : ℕ) :
    (natPrefix x (n+1)).getLastD 0=x n := by
  rw [natPrefix_append]
  simp

theorem natPrefix_eq_iff (x y : Baire) (n : ℕ) :
    natPrefix x n=natPrefix y n ↔ ∀ j<n,x j=y j := by
  constructor
  · intro h j hj
    have i := congrArg (fun s : NatWord=>s[j]?) h
    have v (u : Baire) : (natPrefix u n)[j]?=some (u j) := by
      rw [List.getElem?_eq_getElem (by rw [natPrefix_len]; exact hj)]
      simp only [natPrefix,List.getElem_ofFn]
    simpa only [v,Option.some.injEq] using i
  · intro h
    refine List.ext_getElem (by simp only [natPrefix_len]) ?_
    intro j _ hj
    simp only [natPrefix_len] at hj
    simpa only [natPrefix,List.getElem_ofFn] using h j hj

theorem natPrefix_fiber_open (p : NatWord) :
    IsOpen ({x : Baire | natPrefix x p.length=p}) := by
  by_cases h : ({x : Baire | natPrefix x p.length=p}).Nonempty
  · obtain ⟨x,hx⟩ := h
    have hx' : natPrefix x p.length=p := hx
    rw [show ({y : Baire | natPrefix y p.length=p})=PiNat.cylinder x p.length from by
      ext y
      change natPrefix y p.length=p ↔ _
      rw [←hx',natPrefix_len,PiNat.mem_cylinder_iff,natPrefix_eq_iff]]
    exact PiNat.isOpen_cylinder (E:=fun _ : ℕ=>ℕ) _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact isOpen_empty

/-- Only genuine clopen finite observations of a random tree are used. -/
structure PrefixEventBank where
  nodes : NatWord→Set Tape
  nodes_clopen : ∀ p,IsClopen (nodes p)
  prefix_mono : ∀ x : Baire, Antitone (fun n=>nodes (natPrefix x n))

def PrefixEventBank.body (B : PrefixEventBank) (r : Tape) : Set Baire :=
  {x | ∀ n,r∈B.nodes (natPrefix x n)}

def PrefixEventBank.owners (B : PrefixEventBank) (x : Baire) : Set Tape :=
  ⋂ n,B.nodes (natPrefix x n)

def PrefixEventBank.pairTail (B : PrefixEventBank) (n L : ℕ) : Set (Tape×Tape) :=
  ⋃ p : {p : NatWord // p.length=n+1 ∧ L<p.getLastD 0},B.nodes p.val×ˢB.nodes p.val

theorem PrefixEventBank.pairTail_open (B : PrefixEventBank) (n L : ℕ) :
    IsOpen (B.pairTail n L) :=
  isOpen_iUnion (fun p=>(B.nodes_clopen p.val).2.prod (B.nodes_clopen p.val).2)

theorem PrefixEventBank.pairTail_antitone (B : PrefixEventBank) (n : ℕ) :
    Antitone (B.pairTail n) := by
  intro i j hij z hz
  obtain ⟨p,hp⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨⟨p.val,p.property.1,hij.trans_lt p.property.2⟩,hp⟩

abbrev fairPair := fairHaar.prod fairHaar

theorem fairPair_diagonal_zero : fairPair {z : Tape×Tape | z.1=z.2}=0 := by
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  have he (x : Tape) : Prod.mk x ⁻¹' {z : Tape×Tape | z.1=z.2}={x} := by
    ext y
    exact eq_comm
  simp only [he,measure_singleton,lintegral_zero]

theorem PrefixEventBank.offDiag_choose_cut (B : PrefixEventBank)
    (cap : ∀ r s : Tape,r≠s→∀ n,∃ L,∀ p : NatWord,p.length=n+1→
      r∈B.nodes p→s∈B.nodes p→p.getLastD 0≤L)
    (n : ℕ) : ∃ L, fairPair (B.pairTail n L)<budget n := by
  have sub : (⋂ L,B.pairTail n L)⊆{z : Tape×Tape | z.1=z.2} := by
    intro z hz
    by_contra hn
    obtain ⟨L,hL⟩ := cap z.1 z.2 hn n
    obtain ⟨p,hp⟩ := mem_iUnion.mp (mem_iInter.mp hz L)
    exact (not_lt_of_ge (hL _ p.property.1 hp.1 hp.2)) p.property.2
  have hn := measure_mono_null sub fairPair_diagonal_zero
  rw [(B.pairTail_antitone n).measure_iInter
    (fun L=>(B.pairTail_open n L).measurableSet.nullMeasurableSet)
    ⟨0,measure_ne_top _ _⟩] at hn
  apply iInf_lt_iff.mp
  rw [hn]
  exact budget_pos _

theorem budget_tsum_finite : (∑' n,budget n)≠∞ := by
  have eq : (∑' n,budget n)=1 := by
    rw [show (fun n=>budget n)=(fun n : ℕ=>(2⁻¹ : ℝ≥0∞)^n*2⁻¹) from by funext n; exact pow_succ _ _]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric_two]
    exact ENNReal.mul_inv_cancel (by simp) (by simp)
  rw [eq]
  exact ENNReal.one_ne_top

theorem PrefixEventBank.owners_null_off_common_bound (B : PrefixEventBank)
    (cap : ∀ r s : Tape,r≠s→∀ n,∃ L,∀ p : NatWord,p.length=n+1→
      r∈B.nodes p→s∈B.nodes p→p.getLastD 0≤L) :
    ∃ h : Baire,∀ x,¬BaireEventuallyBelow x h→fairHaar (B.owners x)=0 := by
  choose f hf using B.offDiag_choose_cut cap
  refine ⟨f,?_⟩
  have ht : (∑' n,fairPair (B.pairTail n (f n)))≠∞ :=
    ne_top_of_le_ne_top budget_tsum_finite (ENNReal.tsum_le_tsum (fun n=>(hf n).le))
  have ae : ∀ᵐ z ∂fairPair, {n | z∈B.pairTail n (f n)}.Finite :=
    ae_finite_setOfPred_mem ht
  intro x hx
  have ssub : B.owners x×ˢB.owners x⊆
      {z : Tape×Tape | ¬{n | z∈B.pairTail n (f n)}.Finite} := by
    intro z hz hf
    have he := hf.eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at he
    apply hx
    filter_upwards [he] with n hn
    by_contra! hl
    change z∉B.pairTail n (f n) at hn
    exact hn (mem_iUnion.mpr ⟨⟨natPrefix x (n+1),natPrefix_len _ _,
      by rw [natPrefix_last]; exact hl⟩,
      mem_iInter.mp hz.1 (n+1),mem_iInter.mp hz.2 (n+1)⟩)
  have hz := measure_mono_null ssub (ae_iff.mp ae)
  rw [Measure.prod_prod,mul_eq_zero] at hz
  exact hz.elim id id

/-- At an arbitrary raw input, the included prefix events are nested.
Their countable union therefore has the same budget bound as each prefix. -/
theorem PrefixEventBank.incidence_test (B : PrefixEventBank) {A : Set Tape}
    (g : A→Baire) (hg : Continuous g) :
    ∃ N : RawHitTest,∀ (a : A) r,
      g a∈B.body r→fairHaar (B.owners (g a))=0→(r,a.val)∈N.carrier := by
  let Q (n : ℕ) := {p : NatWord // fairHaar (B.nodes p)<budget n}
  let V (n : ℕ) : Set (Tape×A) :=
    ⋃ p : Q n,B.nodes p.val×ˢ(g ⁻¹' {x | natPrefix x p.val.length=p.val})
  have o (n) : IsOpen (V n) := by
    apply isOpen_iUnion
    intro p
    exact (B.nodes_clopen _).2.prod ((natPrefix_fiber_open _).preimage hg)
  have fib (n : ℕ) (a : A) : horizontal (V n) a=
      ⋃ k : {k : ℕ // fairHaar (B.nodes (natPrefix (g a) k))<budget n},
        B.nodes (natPrefix (g a) k.val) := by
    ext r
    constructor
    · intro hr
      obtain ⟨p,hrp,ha⟩ := mem_iUnion.mp hr
      change natPrefix (g a) p.val.length=p.val at ha
      refine mem_iUnion.mpr ⟨⟨p.val.length,?_⟩,?_⟩
      · simpa only [ha] using p.property
      · simpa only [ha] using hrp
    · intro hr
      obtain ⟨k,hk⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨⟨natPrefix (g a) k.val,k.property⟩,hk,
        by simp only [mem_preimage,mem_ofPred_eq,natPrefix_len]⟩
  have hb (n) (a) : fairHaar (horizontal (V n) a)≤budget n := by
    rw [fib]
    have d : Directed (· ⊆ ·) (fun k : {k : ℕ // fairHaar (B.nodes (natPrefix (g a) k))<budget n}=>
        B.nodes (natPrefix (g a) k.val)) := by
      intro i j
      rcases le_total i.val j.val with he|he
      · exact ⟨i,Subset.rfl,B.prefix_mono (g a) he⟩
      · exact ⟨j,B.prefix_mono (g a) he,Subset.rfl⟩
    rw [d.measure_iUnion]
    exact iSup_le (fun i=>i.property.le)
  choose W hW hwB hE using fun n=>extend_relative_raw_open (V n) (o n) (budget n) (hb n)
  refine ⟨⟨W,hW,hwB⟩,?_⟩
  intro a r hr ha
  apply mem_iInter.mpr
  intro n
  have htm : (⨅ k,fairHaar (B.nodes (natPrefix (g a) k)))=0 := by
    rw [←(B.prefix_mono (g a)).measure_iInter
      (fun k=>(B.nodes_clopen _).1.measurableSet.nullMeasurableSet) ⟨0,measure_ne_top _ _⟩]
    exact ha
  obtain ⟨k,hk⟩ := iInf_lt_iff.mp (show (⨅ k,fairHaar (B.nodes (natPrefix (g a) k)))<budget n
    from htm ▸ by exact budget_pos n)
  change r∈horizontal (W n) a.val
  rw [hE n a,fib]
  exact mem_iUnion.mpr ⟨⟨k,hk⟩,hr k⟩

/-- This is the full probabilistic closing reduction of Lemma 8.4.3,
independent of the game that constructs the clopen large-tree bank. -/
theorem class_bounding_from_clopen_tree_bank {Y : Type*} (q : Tape→QuotientCarrier Y)
    (τ : Measure (QuotientCarrier Y)) (none : NoRawHit q τ)
    {A : Set Tape} (g : A→Baire) (hg : Continuous g)
    (B : PrefixEventBank)
    (large : ∀ r,LargeRead q τ g (B.body r))
    (cap : ∀ r s : Tape,r≠s→∀ n,∃ L,∀ p : NatWord,p.length=n+1→
      r∈B.nodes p→s∈B.nodes p→p.getLastD 0≤L) : False := by
  obtain ⟨h,hn⟩ := B.owners_null_off_common_bound cap
  obtain ⟨N,hN⟩ := B.incidence_test g hg
  obtain ⟨r,hr⟩ := (none N).exists
  apply large r h
  refine classSmall_mono hr ?_
  rintro t ⟨a,⟨h1,h2⟩,rfl⟩
  exact hN a r h1 (hn _ h2)

#print axioms class_bounding_from_clopen_tree_bank

#print axioms dense_open_budget
#print axioms translate_gsmall
#print axioms countable_large_read

#print axioms trim_raw_open
#print axioms extend_relative_raw_open
end
end InvariantsUniversality.Chapter8.ClassHitTests
