import IUActualSurvivalTruth
import IUActualSurvivalWitness
import IUActualSurvivalRestriction
import IUActualSharpHeights

/-!
# The original tail type after set forcing

Moving positions remain ordinal parameters of the translated formula.
The check names are bound internally. Fixed slots are actual names from
the original smaller ground, including the deciding condition.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

variable {W : Arena.{u}} {Y B R : ZFSet.{u}} {I : Type} {n : ℕ}

/-- An entry in a genuine check-name certificate. -/
def checkEntry (M C x y : ZFSet.{u}) : Prop :=
  ∃ F ∈ M, CheckFormula.Covers M C x F ∧ ZFSet.pair x y ∈ F

theorem DP.checkEntry {C x y : Fn.{u} I} (hc : DF C) (hx : DF x) (hy : DF y) :
    DP (I := I) (fun U v => Survival.checkEntry U.X (C U v) (x U v) (y U v)) := by
  unfold Survival.checkEntry
  apply DP.exM
  have f := DF.var.{u} (I := I ⊕ Fin 1) (.inr 0)
  exact (DP.covers hc.up hx.up f).and ((hx.up.pair hy.up).mem f)

theorem checkEntry_iff (P : InternalForcing W.X) (S : Schemes W)
    {x : ZFSet.{u}} (hx : x ∈ W.X) (y : ZFSet.{u}) :
    checkEntry W.X P.carrier x y ↔ y = checkName P x := by
  constructor
  · rintro ⟨F,_,hF,e⟩
    exact CheckFormula.value_eq P W.base hF.1 e
  · rintro rfl
    obtain ⟨F,hF,g⟩ := checkGraph P S.check hx
    exact ⟨F,hF,g,CheckFormula.canonical P W.base g⟩

/-- A check name in the larger ground is reflected into the same cut.
No replacement scheme is assumed on the smaller set. -/
theorem checkName_mem_cut (P : InternalForcing W.X) (S : Schemes W)
    (hc : P.carrier ∈ Y) (e : Elementary B Y W.A W.X) {x : ZFSet.{u}} (hx : x ∈ Y) :
    checkName P x ∈ Y := by
  have t (j) := DF.var.{u} (I := Fin 2 ⊕ Fin 1) (.inl j)
  obtain ⟨φ,spec⟩ := DP.checkEntry (t 0) (t 1) (DF.var (I := Fin 2 ⊕ Fin 1) (.inr 0))
  have sub := e.choose
  let v : Fin 2 → ↥Y := ![⟨_,hc⟩,⟨x,hx⟩]
  have test (y : W.X) :
      @Formula.Realize language _ (structureOn W.A W.X) _ φ
        (Sum.elim (inclusion sub ∘ v) (fun _ => y)) ↔ y.val = checkName P x := by
    rw [spec W]
    exact checkEntry_iff P S (sub hx) y.val
  obtain ⟨y,hy⟩ := witnesses_of_elementary sub e φ v
    ⟨_, checkName_mem P S.check (sub hx)⟩ ((test _).mpr rfl)
  have h : y.val = checkName P x := (test _).mp hy
  exact h ▸ y.prop

theorem cut_subset_extension (P : InternalForcing W.X) (S : Schemes W)
    {G : Set P.Conditions} (hg : Generic P G) (tr : Y.IsTransitive) (hc : P.carrier ∈ Y)
    (ho : P.orderCode ∈ Y) (e : Elementary B Y W.A W.X) :
    Y ⊆ extension (restrict P tr hc ho) G := by
  intro x hx
  exact (restrict_mem_iff P tr hc ho G x).mpr ⟨_,checkName_mem_cut P S hc e hx,
    hereditary_checkName P x,(val_checkName P G hg.nonempty x).symm⟩

theorem DP.finiteConjunction {Q : Fin n → Pr.{u} I} (h : ∀ i, DP (Q i)) :
    DP (I := I) (fun U v => ∀ i, Q i U v) := by
  induction n with
  | zero =>
    exact ⟨(⊥ : language.Formula I).not, fun _ _ => by simp⟩
  | succ n ih =>
    have rest := ih (Q := fun i => Q i.succ) (fun i => h i.succ)
    exact ((h 0).and rest).congr fun _ _ => by rw [Fin.forall_fin_succ]

/-- A finite mask records syntactically which free variables move. -/
def actualName {M : ZFSet.{u}} (P : InternalForcing M) (m : Bool) (x : ZFSet.{u}) :=
  if m then checkName P x else x

def slotTest (M C : ZFSet.{u}) (m : Bool) (x y : ZFSet.{u}) : Prop :=
  if m then checkEntry M C x y else y = x

theorem DP.slotTest {C x y : Fn.{u} I} (m : Bool) (hc : DF C) (hx : DF x) (hy : DF y) :
    DP (I := I) (fun U v => Survival.slotTest U.X (C U v) m (x U v) (y U v)) := by
  cases m
  · exact hy.eq hx
  · exact DP.checkEntry hc hx hy

theorem slotTest_iff (P : InternalForcing W.X) (S : Schemes W) (m : Bool)
    {x : ZFSet.{u}} (hx : x ∈ W.X) (y : ZFSet.{u}) :
    slotTest W.X P.carrier m x y ↔ y = actualName P m x := by
  cases m
  · rfl
  · exact checkEntry_iff P S hx y

theorem actualName_mem (P : InternalForcing W.X) (S : Schemes W) (m : Bool)
    {x : ZFSet.{u}} (hx : x ∈ W.X) : actualName P m x ∈ W.X := by
  cases m
  · exact hx
  · exact checkName_mem P S.check hx

/-- The four trailing parameters are the carrier, order, predicate name and
condition. Every check-name certificate is bound inside the formula. -/
theorem DP.mask (m : Fin n → Bool) (φ : language.Formula (Fin n)) :
    DP.{u} (I := Fin n ⊕ Fin 4) (fun U v => ∃ w : Val (Fin n) U,
      (∀ i, Survival.slotTest U.X (v (.inr 0)).val (m i) (v (.inl i)).val (w i).val) ∧
      Survival.force U.X (v (.inr 0)).val (v (.inr 1)).val (v (.inr 2)).val
        (Subtype.val ∘ w) φ Fin.elim0 (v (.inr 3)).val) := by
  have f (i) := DF.var.{u} (I := (Fin n ⊕ Fin 4) ⊕ Fin n) (.inl (.inr i))
  have x (i) := DF.var.{u} (I := (Fin n ⊕ Fin 4) ⊕ Fin n) (.inl (.inl i))
  have y (i) := DF.var.{u} (I := (Fin n ⊕ Fin 4) ⊕ Fin n) (.inr i)
  have first := DP.finiteConjunction (I := (Fin n ⊕ Fin 4) ⊕ Fin n) (Q := fun i U v =>
    Survival.slotTest U.X (v (.inl (.inr 0))).val (m i) (v (.inl (.inl i))).val (v (.inr i)).val)
    (fun i => DP.slotTest (m i) (f 0) (x i) (y i))
  have second := DP.force (J := (Fin n ⊕ Fin 4) ⊕ Fin n) (v := fun _ w i => (w (.inr i)).val) (b := fun _ _ => Fin.elim0)
    φ (f 0) (f 1) (f 2) y (fun i => i.elim0) (f 3)
  exact (first.and second).exs

theorem masked_iff (P : InternalForcing W.X) (S : Schemes W)
    (m : Fin n → Bool) (φ : language.Formula (Fin n))
    (a : Val (Fin n) W) (p : P.Conditions) :
    (∃ w : Val (Fin n) W,
      (∀ i, slotTest W.X P.carrier (m i) (a i).val (w i).val) ∧
      force W.X P.carrier P.orderCode R (Subtype.val ∘ w) φ Fin.elim0 p.val) ↔
    force W.X P.carrier P.orderCode R (fun i => actualName P (m i) (a i).val)
      φ Fin.elim0 p.val := by
  constructor
  · rintro ⟨w,h,t⟩
    have eq : Subtype.val ∘ w = fun i => actualName P (m i) (a i).val :=
      funext fun i => (slotTest_iff P S (m i) (a i).prop _).mp (h i)
    rwa [eq] at t
  · intro t
    exact ⟨fun i => ⟨_,actualName_mem P S (m i) (a i).prop⟩,
      fun i => (slotTest_iff P S (m i) (a i).prop _).mpr rfl,t⟩

variable {C : ZFSet.{u} → Prop}

/-- Add an arbitrary fixed block of parameters to an aligned tuple. -/
theorem invariant_fixed
    (tail : ∀ ⦃k : ℕ⦄ (ψ : language.Formula (Fin k)) (a b : Val (Fin k) W),
      Silver.Align C Y (Subtype.val ∘ a) (Subtype.val ∘ b) →
      (@Formula.Realize language _ (structureOn W.A W.X) _ ψ a ↔
       @Formula.Realize language _ (structureOn W.A W.X) _ ψ b))
    (sub : Y ⊆ W.X) (a b : Val (Fin n) W)
    (h : Silver.Align C Y (Subtype.val ∘ a) (Subtype.val ∘ b))
    {k : ℕ} (d : Fin k → ↥Y) (ψ : language.Formula (Fin n ⊕ Fin k)) :
    @Formula.Realize language _ (structureOn W.A W.X) _ ψ (Sum.elim a (inclusion sub ∘ d)) ↔
    @Formula.Realize language _ (structureOn W.A W.X) _ ψ (Sum.elim b (inclusion sub ∘ d)) := by
  let := structureOn W.A W.X
  let e := Fintype.equivFin (Fin n ⊕ Fin k)
  let f (v : Val (Fin n) W) := Sum.elim v (inclusion sub ∘ d) ∘ e.symm
  have g : Silver.Align C Y (Subtype.val ∘ f a) (Subtype.val ∘ f b) := by
    constructor
    · intro i
      simp only [f, Function.comp_apply]
      cases e.symm i with
      | inl j => exact h.1 j
      | inr j => exact .inl ⟨(d j).prop,rfl⟩
    · intro i j
      simp only [f, Function.comp_apply]
      cases e.symm i with
      | inr l => exact fun hn => (hn (d l).prop).elim
      | inl l =>
        cases e.symm j with
        | inr r => exact fun _ hn => (hn (d r).prop).elim
        | inl r => exact h.2 l r
  simpa only [Formula.realize_relabel,f,Function.comp_def,Equiv.symm_apply_apply] using
    tail (ψ.relabel e) (f a) (f b) g

theorem invariant_force (P : InternalForcing W.X) (S : Schemes W)
    (tr : Y.IsTransitive) (hc : P.carrier ∈ Y) (ho : P.orderCode ∈ Y) (hR : R ∈ Y)
    (sub : Y ⊆ W.X)
    (tail : ∀ ⦃k : ℕ⦄ (ψ : language.Formula (Fin k)) (a b : Val (Fin k) W),
      Silver.Align C Y (Subtype.val ∘ a) (Subtype.val ∘ b) →
      (@Formula.Realize language _ (structureOn W.A W.X) _ ψ a ↔
       @Formula.Realize language _ (structureOn W.A W.X) _ ψ b))
    (a b : Val (Fin n) W) (h : Silver.Align C Y (Subtype.val ∘ a) (Subtype.val ∘ b))
    (m : Fin n → Bool) (φ : language.Formula (Fin n)) (p : P.Conditions) :
    force W.X P.carrier P.orderCode R (fun i => actualName P (m i) (a i).val) φ Fin.elim0 p.val ↔
    force W.X P.carrier P.orderCode R (fun i => actualName P (m i) (b i).val) φ Fin.elim0 p.val := by
  let d : Fin 4 → ↥Y := ![⟨_,hc⟩,⟨_,ho⟩,⟨_,hR⟩,⟨_,tr.mem_trans p.prop hc⟩]
  obtain ⟨ψ,spec⟩ := DP.mask.{u} m φ
  have test (v : Val (Fin n) W) :
      @Formula.Realize language _ (structureOn W.A W.X) _ ψ (Sum.elim v (inclusion sub ∘ d)) ↔
      force W.X P.carrier P.orderCode R (fun i => actualName P (m i) (v i).val)
        φ Fin.elim0 p.val := by
    rw [spec W]
    exact masked_iff P S m φ v p
  exact (test a).symm.trans ((invariant_fixed tail sub a b h d ψ).trans (test b))

/-- In fixed positions pick one old name for both values. Moving positions
are left untouched and ordered exactly as in the evaluated tuples. -/
theorem aligned_inputs (P : InternalForcing W.X)
    {G : Set P.Conditions} (hg : Generic P G) (tr : Y.IsTransitive) (hc : P.carrier ∈ Y)
    (ho : P.orderCode ∈ Y) (sub : Y ⊆ W.X)
    (old : Y ⊆ extension (restrict P tr hc ho) G)
    (ground : ∀ x, C x → x ∈ W.X) (v w : Fin n → ↥(extension P G))
    (h : Silver.Align C (extension (restrict P tr hc ho) G) (Subtype.val ∘ v) (Subtype.val ∘ w)) :
    ∃ (m : Fin n → Bool) (a b : Val (Fin n) W),
      Silver.Align C Y (Subtype.val ∘ a) (Subtype.val ∘ b) ∧
      (∀ i, HereditaryName P (actualName P (m i) (a i).val)) ∧
      (∀ i, HereditaryName P (actualName P (m i) (b i).val)) ∧
      (∀ i, (v i).val = val P G (actualName P (m i) (a i).val)) ∧
      (∀ i, (w i).val = val P G (actualName P (m i) (b i).val)) := by
  let D := extension (restrict P tr hc ho) G
  have pick (i : Fin n) : ∃ (m : Bool) (a b : W.X),
      ((a.val ∈ Y ∧ b.val = a.val) ∨
        (a.val ∉ Y ∧ b.val ∉ Y ∧ C a.val ∧ C b.val)) ∧
      (a.val ∉ Y → (v i).val ∉ D ∧ a.val = (v i).val ∧ b.val = (w i).val) ∧
      HereditaryName P (actualName P m a.val) ∧ HereditaryName P (actualName P m b.val) ∧
      (v i).val = val P G (actualName P m a.val) ∧
      (w i).val = val P G (actualName P m b.val) := by
    rcases h.1 i with ⟨hv,e⟩ | ⟨hv,hw,cv,cw⟩
    · obtain ⟨τ,ht,hn,he⟩ := (restrict_mem_iff P tr hc ho G _).mp hv
      exact ⟨false,⟨τ,sub ht⟩,⟨τ,sub ht⟩,.inl ⟨ht,rfl⟩,
        fun bad => (bad ht).elim,hn,hn,he,e.trans he⟩
    · exact ⟨true,⟨_,ground _ cv⟩,⟨_,ground _ cw⟩,
        .inr ⟨fun ht => hv (old ht),fun ht => hw (old ht),cv,cw⟩,
        fun _ => ⟨hv,rfl,rfl⟩,hereditary_checkName P _,hereditary_checkName P _,
        (val_checkName P G hg.nonempty _).symm,
        (val_checkName P G hg.nonempty _).symm⟩
  choose m a b t using pick
  refine ⟨m,a,b,⟨fun i => (t i).1,?_⟩,fun i => (t i).2.2.1,fun i => (t i).2.2.2.1,
    fun i => (t i).2.2.2.2.1,fun i => (t i).2.2.2.2.2⟩
  intro i j hi hj
  obtain ⟨li,ai,bi⟩ := (t i).2.1 hi
  obtain ⟨lj,aj,bj⟩ := (t j).2.1 hj
  simp only [Function.comp_apply,ai,bi,aj,bj]
  exact h.2 i j li lj

/-- Every condition sees the same forcing test on the two ground tuples
of names. The names and their entire pointwise comparison are independent
of which member of the original generic filter decides the test. -/
theorem aligned_names (P : InternalForcing W.X) (S : Schemes W) {G : Set P.Conditions}
    (hg : Generic P G) (tr : Y.IsTransitive) (hc : P.carrier ∈ Y) (ho : P.orderCode ∈ Y)
    (hR : R ∈ Y) (e : Elementary B Y W.A W.X) (ground : ∀ x, C x → x ∈ W.X)
    (tail : ∀ ⦃k : ℕ⦄ (ψ : language.Formula (Fin k)) (a b : Val (Fin k) W),
      Silver.Align C Y (Subtype.val ∘ a) (Subtype.val ∘ b) →
      (@Formula.Realize language _ (structureOn W.A W.X) _ ψ a ↔
       @Formula.Realize language _ (structureOn W.A W.X) _ ψ b))
    (v w : Fin n → ↥(extension P G))
    (h : Silver.Align C (extension (restrict P tr hc ho) G) (Subtype.val ∘ v) (Subtype.val ∘ w)) :
    ∃ a b : Fin n → ZFSet.{u}, (∀ i, a i ∈ W.X) ∧ (∀ i, b i ∈ W.X) ∧
      (∀ i, HereditaryName P (a i)) ∧ (∀ i, HereditaryName P (b i)) ∧
      (∀ i, (v i).val = val P G (a i)) ∧ (∀ i, (w i).val = val P G (b i)) ∧
      ∀ (φ : language.Formula (Fin n)) (p : P.Conditions),
        force W.X P.carrier P.orderCode R a φ Fin.elim0 p.val ↔
        force W.X P.carrier P.orderCode R b φ Fin.elim0 p.val := by
  obtain ⟨m,a,b,align,na,nb,va,wb⟩ := aligned_inputs P hg tr hc ho e.choose
    (cut_subset_extension P S hg tr hc ho e) ground v w h
  exact ⟨_,_,fun i => actualName_mem P S (m i) (a i).prop,
    fun i => actualName_mem P S (m i) (b i).prop,na,nb,va,wb,
    invariant_force P S tr hc ho hR e.choose tail a b align m⟩

/-- Uniform preservation of the given tail type for the very same
ground ordinals and generic, with any predicate name from the cut. -/
theorem extension_tail (P : InternalForcing W.X) (S : Schemes W) {G : Set P.Conditions}
    (hg : Generic P G) (tr : Y.IsTransitive) (hc : P.carrier ∈ Y) (ho : P.orderCode ∈ Y)
    (hR : R ∈ Y) (e : Elementary B Y W.A W.X) (ground : ∀ x, C x → x ∈ W.X)
    (tail : ∀ ⦃k : ℕ⦄ (ψ : language.Formula (Fin k)) (a b : Val (Fin k) W),
      Silver.Align C Y (Subtype.val ∘ a) (Subtype.val ∘ b) →
      (@Formula.Realize language _ (structureOn W.A W.X) _ ψ a ↔
       @Formula.Realize language _ (structureOn W.A W.X) _ ψ b))
    ⦃k : ℕ⦄ (φ : language.Formula (Fin k)) (v w : Fin k → ↥(extension P G))
    (h : Silver.Align C (extension (restrict P tr hc ho) G) (Subtype.val ∘ v) (Subtype.val ∘ w)) :
    @Formula.Realize language _ (structureOn (val P G R) (extension P G)) _ φ v ↔
    @Formula.Realize language _ (structureOn (val P G R) (extension P G)) _ φ w := by
  obtain ⟨a,b,ha,hb,_,_,va,wb,same⟩ := aligned_names P S hg tr hc ho hR e ground tail v w h
  rw [truth P S hg (e.choose hR) φ a ha v va,truth P S hg (e.choose hR) φ b hb w wb]
  exact exists_congr fun p => and_congr_right fun _ => same φ p

end IU.CardinalFoundation.Survival
