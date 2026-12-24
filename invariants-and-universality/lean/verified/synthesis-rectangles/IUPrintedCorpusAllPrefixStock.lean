import IUIndependentPairTests
import Mathlib.Basic.Denumerable

universe u v w
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
noncomputable section

/-- The literal marker domains: no markers at zero, the immediately
preceding alphabet at a successor, and all earlier alphabets at a
nonzero limit. -/
def printedAllowsMarker {a : Ordinal.{u}} (D : DiagramSpec a) (r s : Rank a) : Prop :=
  match D.shape r with
  | .base _ => False
  | .successor p _ _ => s = p.1
  | .limit _ _ _ => s.1 < r.1

theorem printedAllowsMarker_lt {a : Ordinal.{u}} (D : DiagramSpec a) {r s : Rank a}
    (h : printedAllowsMarker D r s) : s.1 < r.1 := by
  unfold printedAllowsMarker at h
  split at h
  · exact h.elim
  · rename_i p hp par he
    subst s
    exact p.2
  · exact h

/-- An actual name is an input slot. Semantic equality will erase
repetitions, not the marker's rank or the dummy. Every marker chain
is finite because its ranks strictly decrease. -/
inductive PrintedAlphabetName {a : Ordinal.{u}} (D : DiagramSpec a) : Rank a → Type (u+1)
  | actual (r : Rank a) (slot : ℕ) : PrintedAlphabetName D r
  | dummy (r : Rank a) : PrintedAlphabetName D r
  | marker {r s : Rank a} (h : printedAllowsMarker D r s)
      (n : PrintedAlphabetName D s) : PrintedAlphabetName D r

abbrev PrintableAlphabetCode (a : Ordinal.{u}) := List (Rank a) × Rank a × Option ℕ

def PrintedAlphabetName.code {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a} :
    PrintedAlphabetName D r → PrintableAlphabetCode a
  | .actual r n => ([],r,some n)
  | .dummy r => ([],r,none)
  | @PrintedAlphabetName.marker _ _ _ s _ n => (s::n.code.1,n.code.2)

theorem PrintedAlphabetName.code_injective {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a} :
    Injective (@PrintedAlphabetName.code a D r) := by
  intro x y h
  induction x with
  | actual r n =>
    cases y with
    | actual r m =>
      exact congrArg (PrintedAlphabetName.actual r)
        (Option.some.inj (congrArg (fun x => x.2.2) h))
    | dummy r => simp [PrintedAlphabetName.code] at h
    | marker hy y => simp [PrintedAlphabetName.code] at h
  | dummy r =>
    cases y with
    | actual r m => simp [PrintedAlphabetName.code] at h
    | dummy r => rfl
    | marker hy y => simp [PrintedAlphabetName.code] at h
  | @marker r s hS x ih =>
    cases y with
    | actual r m => simp [PrintedAlphabetName.code] at h
    | dummy r => simp [PrintedAlphabetName.code] at h
    | @marker r' t hT y =>
      have he := List.cons.inj (congrArg Prod.fst h)
      obtain rfl := he.1
      have hz := congrArg (fun b : PrintableAlphabetCode a => b.2) h
      change x.code.2 = y.code.2 at hz
      have hh : x.code = y.code := Prod.ext he.2 hz
      rw [ih hh]

instance printedAlphabetName_countable {a : Ordinal.{u}} [Countable (Rank a)]
    {D : DiagramSpec a} (r : Rank a) : Countable (PrintedAlphabetName D r) :=
  PrintedAlphabetName.code_injective.countable

/-- Two raw names match when their complete marker chains match and
the actual leaves name equal underlying values. Dummy leaves only
match dummies at the same rank. This is a single cross-input
comparison, not two separately chosen raw occurrence numbers. -/
def alphabetLeafEq {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    (r : Rank a) (u v : Option ℕ) : Prop :=
  match u,v with
  | none,none => True
  | some i,some j => vertexEq D x y r i j
  | _,_ => False

def AlphabetNameEq {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    {r : Rank a} (u v : PrintedAlphabetName D r) : Prop :=
  u.code.1 = v.code.1 ∧ u.code.2.1 = v.code.2.1 ∧
    alphabetLeafEq D x y u.code.2.1 u.code.2.2 v.code.2.2

theorem alphabetNameEq_actual {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    (r : Rank a) (i j : ℕ) :
    AlphabetNameEq D x y (.actual r i) (.actual r j) ↔ vertexEq D x y r i j := by
  simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq]

theorem alphabetNameEq_marker_iff {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    {r s : Rank a} (h₁ h₂ : printedAllowsMarker D r s)
    (p q : PrintedAlphabetName D s) :
    AlphabetNameEq D x y (.marker h₁ p) (.marker h₂ q) ↔ AlphabetNameEq D x y p q := by
  simp [AlphabetNameEq,PrintedAlphabetName.code]

theorem alphabetNameEq_marker_rank {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    {r s t : Rank a} (h₁ : printedAllowsMarker D r s) (h₂ : printedAllowsMarker D r t)
    (p : PrintedAlphabetName D s) (q : PrintedAlphabetName D t)
    (h : AlphabetNameEq D x y (.marker h₁ p) (.marker h₂ q)) : s = t :=
  (List.cons.inj h.1).1

theorem alphabetNameEq_refl {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x : Diagram D) {r : Rank a} (p : PrintedAlphabetName D r) :
    AlphabetNameEq D x x p p := by
  refine ⟨rfl,rfl,?_⟩
  cases hp : p.code.2.2 with
  | none => trivial
  | some n => exact (readsFullVertex L hc D p.code.2.1).equivalence.refl (x,n)

theorem alphabetNameEq_symm {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {x y : Diagram D} {r : Rank a} {p q : PrintedAlphabetName D r}
    (h : AlphabetNameEq D x y p q) : AlphabetNameEq D y x q p := by
  refine ⟨h.1.symm,h.2.1.symm,?_⟩
  rw [← h.2.1]
  have hh := h.2.2
  cases hn : p.code.2.2 <;> cases hm : q.code.2.2 <;> simp only [hn,hm,alphabetLeafEq] at hh ⊢
  rename_i i j
  exact (readsFullVertex L hc D p.code.2.1).equivalence.symm
    (show VertexComparison D id p.code.2.1 (x,i) (y,j) from hh)

theorem alphabetNameEq_trans {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {x y z : Diagram D} {r : Rank a} {p q t : PrintedAlphabetName D r}
    (h : AlphabetNameEq D x y p q) (h' : AlphabetNameEq D y z q t) :
    AlphabetNameEq D x z p t := by
  refine ⟨h.1.trans h'.1,h.2.1.trans h'.2.1,?_⟩
  have hh := h.2.2
  have hh' := h'.2.2
  rw [← h.2.1] at hh'
  cases hn : p.code.2.2 <;> cases hm : q.code.2.2 <;> cases ht : t.code.2.2 <;>
    simp only [hn,hm,ht,alphabetLeafEq] at hh hh' ⊢
  rename_i i j k
  exact (readsFullVertex L hc D p.code.2.1).equivalence.trans
    (show VertexComparison D id p.code.2.1 (x,i) (y,j) from hh)
    (show VertexComparison D id p.code.2.1 (y,j) (z,k) from hh')

def printedAlphabetSetoid {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x : Diagram D) (r : Rank a) : Setoid (PrintedAlphabetName D r) :=
  ⟨AlphabetNameEq D x x,⟨alphabetNameEq_refl D L hc x,
    alphabetNameEq_symm D L hc,alphabetNameEq_trans D L hc⟩⟩

abbrev PrintedSemanticAlphabet {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x : Diagram D) (r : Rank a) :=
  Quotient (printedAlphabetSetoid D L hc x r)

instance printedSemanticAlphabet_countable {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x : Diagram D) (r : Rank a) :
    Countable (PrintedSemanticAlphabet D L hc x r) := by
  let _ : Countable (Rank a) := hc
  exact Quotient.mk_surjective.countable

theorem printedNameComparison_borel {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (p q : PrintedAlphabetName D r) :
    MeasurableSet {d : Diagram D × Diagram D | AlphabetNameEq D d.1 d.2 p q} := by
  classical
  let structural := p.code.1 = q.code.1 ∧ p.code.2.1 = q.code.2.1
  by_cases hs : structural
  · have heq : {d : Diagram D × Diagram D | AlphabetNameEq D d.1 d.2 p q} =
        {d | alphabetLeafEq D d.1 d.2 p.code.2.1 p.code.2.2 q.code.2.2} := by
      ext d
      exact ⟨fun h => h.2.2,fun h => ⟨hs.1,hs.2,h⟩⟩
    rw [heq]
    cases hp : p.code.2.2 <;> cases hq : q.code.2.2
    · exact MeasurableSet.univ
    · exact MeasurableSet.empty
    · exact MeasurableSet.empty
    · rename_i i j
      have h := (readsFullVertex L hc D p.code.2.1).borel (fsBorel L p.code.2.1.1)
      have hm : Measurable (fun d : Diagram D × Diagram D => ((d.1,i),(d.2,j))) :=
        (measurable_fst.prodMk measurable_const).prodMk
          (measurable_snd.prodMk measurable_const)
      exact h.preimage hm
  · have heq : {d : Diagram D × Diagram D | AlphabetNameEq D d.1 d.2 p q} = ∅ := by
      ext d
      exact ⟨fun h => hs ⟨h.1,h.2.1⟩,False.elim⟩
    rw [heq]
    exact MeasurableSet.empty

theorem alphabetNameEq_on_injective {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {x : Diagram D} (hx : injectivePrefixValues D a x)
    {r : Rank a} (p q : PrintedAlphabetName D r) :
    AlphabetNameEq D x x p q ↔ p = q := by
  constructor
  · rintro ⟨hPath,hRank,hSlot⟩
    apply PrintedAlphabetName.code_injective
    apply Prod.ext hPath
    apply Prod.ext hRank
    cases hp : p.code.2.2 <;> cases hq : q.code.2.2 <;> simp only [hp,hq,alphabetLeafEq] at hSlot ⊢
    exact congrArg some (hx p.code.2.1 p.code.2.1.2 _ _ hSlot)
  · rintro rfl
    exact alphabetNameEq_refl D L hc x p

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
noncomputable section
open scoped Classical


/-- A target shape together with its literal identity in the fixed
diagram. Keeping the certificate in a subtype makes shape rewrites
independent of the proof term used in a marker constructor. -/
private def printedNameLiftStep {a : Ordinal.{u}} (D : DiagramSpec a)
    (source target : Rank a) (name : PrintedAlphabetName D source)
    (h : source.1 ≤ target.1) (descend : ∀ p : Before target,
        source.1 ≤ p.1.1 → PrintedAlphabetName D p.1)
    (S : {shape : Shape target // D.shape target = shape}) :
    PrintedAlphabetName D target :=
  if hEq : source = target then hEq ▸ name
  else
    have hlt : source.1 < target.1 := lt_of_le_of_ne h (fun h' => hEq (Subtype.ext h'))
    match S with
    | ⟨.base hz,_⟩ => (not_lt_zero (hz ▸ hlt)).elim
    | ⟨.successor p hP _,hs⟩ =>
      let hLe : source.1 ≤ p.1.1 :=
        le_of_lt_succ (by simpa only [Order.succ_eq_add_one,hP] using hlt)
      PrintedAlphabetName.marker
        (show printedAllowsMarker D target p.1 from by simp [printedAllowsMarker,hs])
        (descend p hLe)
    | ⟨.limit _ _ _,hs⟩ =>
      PrintedAlphabetName.marker
        (show printedAllowsMarker D target source from by simpa [printedAllowsMarker,hs] using hlt)
        name

private theorem printedAlphabetWellFounded (a : Ordinal.{u}) :
    WellFounded (fun r s : Rank a => r.1 < s.1) :=
  InvImage.wf Subtype.val wellFounded_lt

/-- The literal canonical lift iota: identity, successive immediate
markers, or a new earlier-rank marker at a limit. -/
def printedNameLift {a : Ordinal.{u}} (D : DiagramSpec a) (source : Rank a)
    (name : PrintedAlphabetName D source) (target : Rank a) (h : source.1 ≤ target.1) :
    PrintedAlphabetName D target :=
  (printedAlphabetWellFounded a).fix (C := fun t => source.1 ≤ t.1 → PrintedAlphabetName D t)
    (fun t rec hNow => printedNameLiftStep D source t name hNow
      (fun s hs => rec s.1 s.2 hs) ⟨D.shape t,rfl⟩) target h

private theorem printedNameLift_unfold {a : Ordinal.{u}} (D : DiagramSpec a) (source target : Rank a)
    (name : PrintedAlphabetName D source) (h : source.1 ≤ target.1) :
    printedNameLift D source name target h =
      printedNameLiftStep D source target name h
        (fun p hp => printedNameLift D source name p.1 hp) ⟨D.shape target,rfl⟩ := by
  conv_lhs => unfold printedNameLift
  rw [WellFounded.fix_eq]
  rfl

theorem printedNameLift_self {a : Ordinal.{u}} (D : DiagramSpec a) (r : Rank a)
    (n : PrintedAlphabetName D r) :
    printedNameLift D r n r le_rfl = n := by
  rw [printedNameLift_unfold]
  simp [printedNameLiftStep]

theorem printedNameLift_successor {a : Ordinal.{u}} (D : DiagramSpec a)
    (r t : Rank a) (h : r.1 ≤ t.1) (he : r ≠ t) (p : PrintedAlphabetName D r)
    (k : Before t) (hk : k.1.1+1 = t.1) (kp : Option (ParentSpec t))
    (hs : D.shape t = .successor k hk kp) (hLe : r.1 ≤ k.1.1) :
    printedNameLift D r p t h = .marker
      (show printedAllowsMarker D t k.1 from by simp [printedAllowsMarker,hs])
      (printedNameLift D r p k.1 hLe) := by
  rw [printedNameLift_unfold]
  rw [show (⟨D.shape t,rfl⟩ : {s : Shape t // D.shape t = s}) =
    ⟨.successor k hk kp,hs⟩ from Subtype.ext hs]
  simp [printedNameLiftStep,he]

theorem printedNameLift_limit {a : Ordinal.{u}} (D : DiagramSpec a)
    (r t : Rank a) (h : r.1 ≤ t.1) (he : r ≠ t) (p : PrintedAlphabetName D r)
    (hl : IsSuccLimit t.1) (ls : ℕ → Before t) (ci : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ)
    (hs : D.shape t = .limit hl ls ci) (hlt : r.1 < t.1) :
    printedNameLift D r p t h = .marker
      (show printedAllowsMarker D t r from by simpa [printedAllowsMarker,hs] using hlt) p := by
  rw [printedNameLift_unfold]
  rw [show (⟨D.shape t,rfl⟩ : {s : Shape t // D.shape t = s}) =
    ⟨.limit hl ls ci,hs⟩ from Subtype.ext hs]
  simp [printedNameLiftStep,he]

theorem printedNameLift_preserves_reflects {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (r t : Rank a) (h : r.1 ≤ t.1) (p q : PrintedAlphabetName D r) :
    AlphabetNameEq D x y (printedNameLift D r p t h) (printedNameLift D r q t h) ↔
      AlphabetNameEq D x y p q := by
  by_cases he : r = t
  · subst t
    rw [printedNameLift_self,printedNameLift_self]
  · have hlt : r.1 < t.1 := lt_of_le_of_ne h (fun e => he (Subtype.ext e))
    cases hS : D.shape t with
    | base hz => exact (not_lt_zero (hz ▸ hlt)).elim
    | successor k hk kp =>
      have hLe : r.1 ≤ k.1.1 := le_of_lt_succ
        (by simpa only [Order.succ_eq_add_one,hk] using hlt)
      rw [printedNameLift_successor D r t h he p k hk kp hS hLe,
          printedNameLift_successor D r t h he q k hk kp hS hLe,alphabetNameEq_marker_iff]
      exact printedNameLift_preserves_reflects D x y r k.1 hLe p q
    | limit hl ls ci =>
      rw [printedNameLift_limit D r t h he p hl ls ci hS hlt,
          printedNameLift_limit D r t h he q hl ls ci hS hlt,alphabetNameEq_marker_iff]
termination_by t.1
decreasing_by exact k.2

def printedSemanticLift {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x : Diagram D) (r t : Rank a) (h : r.1 ≤ t.1) :
    PrintedSemanticAlphabet D L hc x r ↪ PrintedSemanticAlphabet D L hc x t where
  toFun := Quotient.map (fun p => printedNameLift D r p t h)
    (fun p q hp => (printedNameLift_preserves_reflects D x x r t h p q).mpr hp)
  inj' := by
    intro p q
    refine Quotient.inductionOn₂ p q (fun p q hEq => Quotient.sound ?_)
    exact (printedNameLift_preserves_reflects D x x r t h p q).mp (Quotient.exact hEq)

theorem printedNameCounterpart_below_prefix {a : Ordinal.{u}} (D : DiagramSpec a)
    {x y : Diagram D} {b : Ordinal.{u}} (hP : Prefix D b x y) {r : Rank a}
    (hr : r.1 < b) (p : PrintedAlphabetName D r) :
    ∃ q, AlphabetNameEq D x y p q := by
  induction p with
  | actual r n =>
    obtain ⟨m,hm⟩ := (hP r hr).1 n
    exact ⟨.actual r m,(alphabetNameEq_actual D x y r n m).mpr hm⟩
  | dummy r =>
    exact ⟨.dummy r,⟨rfl,rfl,trivial⟩⟩
  | @marker r s h p ih =>
    obtain ⟨q,hq⟩ := ih ((printedAllowsMarker_lt D h).trans hr)
    exact ⟨.marker h q,(alphabetNameEq_marker_iff D x y h h p q).mpr hq⟩

theorem printedBothNameCounterparts_before_or_at {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {x y : Diagram D}
    {r : Rank a} (hP : Prefix D r.1 x y) :
    ((∀ p : PrintedAlphabetName D r, ∃ q, AlphabetNameEq D x y p q) ∧
      (∀ q : PrintedAlphabetName D r, ∃ p, AlphabetNameEq D x y p q)) ↔ rosterEq D x y r := by
  constructor
  · rintro ⟨hL,hR⟩
    refine ⟨?_,?_⟩
    · intro i
      obtain ⟨q,hq⟩ := hL (.actual r i)
      cases q with
      | actual _ j => exact ⟨j,(alphabetNameEq_actual D x y r i j).mp hq⟩
      | dummy _ => exact (show False from hq.2.2).elim
      | marker h q => have hn := hq.1; simp [PrintedAlphabetName.code] at hn
    · intro j
      obtain ⟨p,hp⟩ := hR (.actual r j)
      cases p with
      | actual _ i => exact ⟨i,(alphabetNameEq_actual D x y r i j).mp hp⟩
      | dummy _ => exact (show False from hp.2.2).elim
      | marker h p => have hn := hp.1; simp [PrintedAlphabetName.code] at hn
  · intro hR
    have hNext : Prefix D (r.1+1) x y := by
      intro t ht
      by_cases he : t = r
      · exact he.symm ▸ hR
      · exact hP t (lt_of_le_of_ne (le_of_lt_succ (by simpa only [Order.succ_eq_add_one] using ht))
          (fun e => he (Subtype.ext e)))
    refine ⟨printedNameCounterpart_below_prefix D hNext ?_,?_⟩
    · simpa only [Order.succ_eq_add_one] using (Order.lt_succ r.1)
    · intro q
      obtain ⟨p,hp⟩ := printedNameCounterpart_below_prefix D
        ((prefixEquivalence L hc D (r.1+1)).symm hNext)
        (r:=r) (by simpa only [Order.succ_eq_add_one] using (Order.lt_succ r.1)) q
      exact ⟨p,alphabetNameEq_symm D L hc hp⟩

/-- First-occurrence labels of the semantic alphabet, in one fixed
raw syntactic enumeration. The enumeration may repeat syntax; it
does not create spurious letters when the alphabet is finite. -/
def firstAlphabetOccurrence {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (enum : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) (n : ℕ) : ℕ :=
  Nat.find (show ∃ i, AlphabetNameEq D x x (enum i) (enum n) from
    ⟨n,alphabetNameEq_refl D L hc x _⟩)

theorem firstAlphabetOccurrence_spec {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (enum : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) (n : ℕ) :
    AlphabetNameEq D x x (enum (firstAlphabetOccurrence D L hc enum x n)) (enum n) := by
  unfold firstAlphabetOccurrence
  exact Nat.find_spec (show ∃ i, AlphabetNameEq D x x (enum i) (enum n) from
    ⟨n,alphabetNameEq_refl D L hc x _⟩)

theorem firstAlphabetOccurrence_eq_iff {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (enum : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) (n m : ℕ) :
    firstAlphabetOccurrence D L hc enum x n = firstAlphabetOccurrence D L hc enum x m ↔
      AlphabetNameEq D x x (enum n) (enum m) := by
  constructor
  · intro h
    exact alphabetNameEq_trans D L hc
      (alphabetNameEq_symm D L hc (firstAlphabetOccurrence_spec D L hc enum x n))
      (h.symm ▸ firstAlphabetOccurrence_spec D L hc enum x m)
  · intro h
    unfold firstAlphabetOccurrence
    exact Nat.find_congr (alphabetNameEq_refl D L hc x (enum n)) (fun i _ =>
      ⟨fun h' => alphabetNameEq_trans D L hc h' h,
       fun h' => alphabetNameEq_trans D L hc h' (alphabetNameEq_symm D L hc h)⟩)

theorem firstAlphabetOccurrence_idempotent {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (enum : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) (n : ℕ) :
    firstAlphabetOccurrence D L hc enum x (firstAlphabetOccurrence D L hc enum x n) =
      firstAlphabetOccurrence D L hc enum x n :=
  (firstAlphabetOccurrence_eq_iff D L hc enum x _ _).mpr
    (firstAlphabetOccurrence_spec D L hc enum x n)

theorem firstAlphabetOccurrence_borel {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (enum : ℕ → PrintedAlphabetName D r) (n : ℕ) :
    Measurable (fun x => firstAlphabetOccurrence D L hc enum x n) := by
  classical
  apply measurable_to_countable
  intro y
  generalize firstAlphabetOccurrence D L hc enum y n = i
  let E (j : ℕ) : Set (Diagram D) := {x | AlphabetNameEq D x x (enum j) (enum n)}
  have hE (j : ℕ) : MeasurableSet (E j) :=
    (printedNameComparison_borel D L hc (enum j) (enum n)).preimage (measurable_id.prodMk measurable_id)
  have heq : (fun x => firstAlphabetOccurrence D L hc enum x n) ⁻¹' {i} =
      E i ∩ ⋂ j : Fin i, (E j.1)ᶜ := by
    ext x
    change (firstAlphabetOccurrence D L hc enum x n = i) ↔ x ∈ E i ∧ x ∈ ⋂ j : Fin i, (E j.1)ᶜ
    unfold firstAlphabetOccurrence
    rw [Nat.find_eq_iff]
    exact and_congr_right (fun _ => ⟨fun h => mem_iInter.mpr (fun j => h _ j.2),
      fun h j hj => mem_iInter.mp h ⟨j,hj⟩⟩)
  rw [heq]
  exact (hE i).inter (MeasurableSet.iInter (fun j => (hE j.1).compl))

theorem firstAlphabetOccurrence_constant_on_generic {a : Ordinal.{u}}
    (D : DiagramSpec a) (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {r : Rank a} (enum : ℕ → PrintedAlphabetName D r)
    (x y : Diagram D) (hx : x ∈ printedGenericDiagrams D) (hy : y ∈ printedGenericDiagrams D)
    (n : ℕ) :
    firstAlphabetOccurrence D L hc enum x n = firstAlphabetOccurrence D L hc enum y n := by
  unfold firstAlphabetOccurrence
  exact Nat.find_congr (alphabetNameEq_refl D L hc x (enum n)) (fun i _ =>
    (alphabetNameEq_on_injective D L hc (printedGenericDiagrams_injective D a hx) _ _).trans
      (alphabetNameEq_on_injective D L hc (printedGenericDiagrams_injective D a hy) _ _).symm)

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open scoped Classical
noncomputable section

/-- On an arbitrary raw diagram, membership uses the semantic value,
not the raw column number. Thus it is already well defined before
passing to distinct rosters. -/
def printedNeighborMembership {a : Ordinal.{u}} (D : DiagramSpec a)
    (x : Diagram D) (s : Rank a) (row : ℕ → Bool) : PrintedAlphabetName D s → Prop
  | .actual _ n => ∃ i, row i = true ∧ vertexEq D x x s i n
  | .dummy _ => False
  | .marker .. => False

theorem printedNeighborMembership_on_generic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {x : Diagram D} (hx : x ∈ printedGenericDiagrams D)
    (s : Rank a) (row : ℕ → Bool) (n : ℕ) :
    printedNeighborMembership D x s row (.actual s n) ↔ row n = true := by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := h
    have he' := printedGenericDiagrams_injective D a hx s s.2 i n he
    simpa only [he'] using hi
  · intro h
    exact ⟨n,h,(readsFullVertex L hc D s).equivalence.refl (x,n)⟩

theorem printedNeighborMembership_borel {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a))
    (s : Rank a) (row : Diagram D → ℕ → Bool) (hRow : Measurable row)
    (n : PrintedAlphabetName D s) :
    MeasurableSet {x | printedNeighborMembership D x s (row x) n} := by
  cases n with
  | actual _ n =>
    have hE (i : ℕ) : MeasurableSet {x : Diagram D | vertexEq D x x s i n} := by
      have h := (readsFullVertex L hc D s).borel (fsBorel L s.1)
      have hm : Measurable (fun x : Diagram D => ((x,i),(x,n))) :=
        (measurable_id.prodMk measurable_const).prodMk (measurable_id.prodMk measurable_const)
      exact h.preimage hm
    have heq : {x | printedNeighborMembership D x s (row x) (.actual s n)} =
        ⋃ i : ℕ, {x | row x i = true} ∩ {x | vertexEq D x x s i n} := by
      ext x
      rw [mem_iUnion]
      rfl
    rw [heq]
    exact MeasurableSet.iUnion (fun i =>
      ((measurable_pi_apply i).comp hRow (measurableSet_singleton true)).inter (hE i))
  | dummy _ => exact MeasurableSet.empty
  | marker _ _ => exact MeasurableSet.empty

/-- All lower alphabet comparisons are available on BOTH sides of a
shared prefix. Agreement of neighbor sets is exactly agreement of
the membership bit against every pair of shared test letters. -/
theorem printedNeighborMembership_cross_iff {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a))
    {x y : Diagram D} (s : Rank a) (hs : rosterEq D x y s) (a b : ℕ → Bool) :
    neighborEq (vertexEq D x y s) a b ↔
      ∀ p q : PrintedAlphabetName D s, AlphabetNameEq D x y p q →
        (printedNeighborMembership D x s a p ↔ printedNeighborMembership D y s b q) := by
  let E := (readsFullVertex L hc D s).equivalence
  have eTrans {x y z : Diagram D} {i j k : ℕ}
      (h : vertexEq D x y s i j) (h' : vertexEq D y z s j k) : vertexEq D x z s i k :=
    E.trans (show VertexComparison D id s (x,i) (y,j) from h)
      (show VertexComparison D id s (y,j) (z,k) from h')
  have eSym {x y : Diagram D} {i j : ℕ} (h : vertexEq D x y s i j) : vertexEq D y x s j i :=
    E.symm (show VertexComparison D id s (x,i) (y,j) from h)
  constructor
  · intro h p q e
    cases p with
    | actual r i =>
      cases q with
      | actual r j =>
        have e' := (alphabetNameEq_actual D x y s i j).mp e
        constructor
        · rintro ⟨l,hl,hli⟩
          obtain ⟨m,hm,hlm⟩ := h.1 l hl
          exact ⟨m,hm,eTrans (eSym hlm) (eTrans hli e')⟩
        · rintro ⟨m,hm,hmj⟩
          obtain ⟨l,hl,hlm⟩ := h.2 m hm
          exact ⟨l,hl,eTrans hlm (eTrans hmj (eSym e'))⟩
      | dummy r => exact (show False from e.2.2).elim
      | marker h q =>
        have he := e.1
        simp [PrintedAlphabetName.code] at he
    | dummy r =>
      cases q with
      | actual r j => exact (show False from e.2.2).elim
      | dummy r => exact Iff.rfl
      | marker h q => exact Iff.rfl
    | marker h p =>
      cases q with
      | actual r j =>
        have he := e.1
        simp [PrintedAlphabetName.code] at he
      | dummy r => exact Iff.rfl
      | marker h' q => exact Iff.rfl
  · intro h
    constructor
    · intro n hn
      obtain ⟨m,hnm⟩ := hs.1 n
      have hPair := h (.actual s n) (.actual s m) ((alphabetNameEq_actual D x y s n m).mpr hnm)
      obtain ⟨j,hj,hjm⟩ := hPair.mp ⟨n,hn,E.refl (x,n)⟩
      exact ⟨j,hj,eTrans hnm (eSym hjm)⟩
    · intro m hm
      obtain ⟨n,hnm⟩ := hs.2 m
      have hPair := h (.actual s n) (.actual s m) ((alphabetNameEq_actual D x y s n m).mpr hnm)
      obtain ⟨j,hj,hjn⟩ := hPair.mpr ⟨m,hm,E.refl (y,m)⟩
      exact ⟨j,hj,eTrans hjn hnm⟩

def alphabetParentIndicator {a : Ordinal.{u}} (D : DiagramSpec a) (x : Diagram D)
    {s : Rank a} (parent : Option (PrintedAlphabetName D s)) (p : PrintedAlphabetName D s) : Prop :=
  ∃ q, parent = some q ∧ AlphabetNameEq D x x p q

def printedSuccessorRho {a : Ordinal.{u}} (D : DiagramSpec a) (x : Diagram D)
    (s : Rank a) (row : ℕ → Bool) (parent : Option (PrintedAlphabetName D s))
    (t : PrintedAlphabetName D s) : ℕ :=
  2 * (if printedNeighborMembership D x s row t then 1 else 0) +
    (if alphabetParentIndicator D x parent t then 1 else 0)

theorem printedSuccessorRho_decode {a : Ordinal.{u}} (D : DiagramSpec a)
    (x y : Diagram D) (s : Rank a) (r u : ℕ → Bool)
    (p q : Option (PrintedAlphabetName D s)) (n m : PrintedAlphabetName D s) :
    printedSuccessorRho D x s r p n = printedSuccessorRho D y s u q m ↔
      (printedNeighborMembership D x s r n ↔ printedNeighborMembership D y s u m) ∧
      (alphabetParentIndicator D x p n ↔ alphabetParentIndicator D y q m) := by
  unfold printedSuccessorRho
  split <;> split <;> split <;> split <;> simp_all

/-- The actual parent belongs to the earlier alphabet by the literal
canonical lift. A missing parent is not a dummy parent. -/
def printedSuccessorParentName {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1 = r.1)
    (p : Option (ParentSpec r)) (i : ℕ) : Option (PrintedAlphabetName D s) :=
  p.map fun k =>
    printedNameLift D k.rank.1 (.actual k.rank.1 (k.parent i)) s
      (le_of_lt_succ (by simpa only [Order.succ_eq_add_one,hs] using k.rank.2))

/-- The even and odd bits of rho are jointly complete for the actual
successor datum. In the converse, the old shared prefix supplies a
mate for the lifted parent, so a different parent cannot disappear
when comparing the two finite-word testers. -/
theorem printedActualRho_iff_shapeEq {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {x y : Diagram D}
    {r : Rank a} (s : Before r) (hs : s.1.1+1 = r.1) (hPre : Prefix D r.1 x y)
    (p : Option (ParentSpec r)) (lx ly : ℕ → Bool) (i j : ℕ) :
    (∀ n m : PrintedAlphabetName D s.1, AlphabetNameEq D x y n m →
      printedSuccessorRho D x s.1 lx (printedSuccessorParentName D r s.1 hs p i) n =
      printedSuccessorRho D y s.1 ly (printedSuccessorParentName D r s.1 hs p j) m) ↔
      shapeEq (.successor s hs p) (fun t => vertexEq D x y t.1) lx ly i j := by
  have hNm := printedNeighborMembership_cross_iff D L hc s.1 (hPre s.1 s.2) lx ly
  have hPar : (∀ n m : PrintedAlphabetName D s.1, AlphabetNameEq D x y n m →
      (alphabetParentIndicator D x (printedSuccessorParentName D r s.1 hs p i) n ↔
       alphabetParentIndicator D y (printedSuccessorParentName D r s.1 hs p j) m)) ↔
      parentEq (fun t => vertexEq D x y t.1) p i j := by
    cases p with
    | none => simp [printedSuccessorParentName,alphabetParentIndicator,parentEq]
    | some k =>
      let hLe : k.rank.1.1 ≤ s.1.1 :=
        le_of_lt_succ (by simpa only [Order.succ_eq_add_one,hs] using k.rank.2)
      let pX := printedNameLift D k.rank.1 (.actual k.rank.1 (k.parent i)) s.1 hLe
      let pY := printedNameLift D k.rank.1 (.actual k.rank.1 (k.parent j)) s.1 hLe
      have test (n m : PrintedAlphabetName D s.1) :
          (alphabetParentIndicator D x (printedSuccessorParentName D r s.1 hs (.some k) i) n ↔
           alphabetParentIndicator D y (printedSuccessorParentName D r s.1 hs (.some k) j) m) ↔
          (AlphabetNameEq D x x n pX ↔ AlphabetNameEq D y y m pY) := by
        simp [printedSuccessorParentName,alphabetParentIndicator,pX,pY]
      have hLift : AlphabetNameEq D x y pX pY ↔ parentEq (fun t => vertexEq D x y t.1) (.some k) i j :=
        (printedNameLift_preserves_reflects D x y k.rank.1 s.1 hLe _ _).trans
          (alphabetNameEq_actual D x y k.rank.1 _ _)
      constructor
      · intro h
        obtain ⟨z,hz⟩ := printedNameCounterpart_below_prefix D hPre s.2 pX
        have he := (test pX z).mp (h pX z hz)
        exact hLift.mp (alphabetNameEq_trans D L hc hz
          (he.mp (alphabetNameEq_refl D L hc x pX)))
      · intro h n m hnm
        have hp := hLift.mpr h
        apply (test n m).mpr
        constructor
        · intro hn
          exact alphabetNameEq_trans D L hc (alphabetNameEq_symm D L hc hnm)
            (alphabetNameEq_trans D L hc hn hp)
        · intro hm
          exact alphabetNameEq_trans D L hc hnm (alphabetNameEq_trans D L hc hm
            (alphabetNameEq_symm D L hc hp))
  change _ ↔ neighborEq (vertexEq D x y s.1) lx ly ∧
    parentEq (fun t => vertexEq D x y t.1) p i j
  constructor
  · intro h
    exact ⟨hNm.mpr (fun n m he => (printedSuccessorRho_decode D x y s.1 lx ly _ _ n m).mp
      (h n m he) |>.1),hPar.mp (fun n m he => (printedSuccessorRho_decode D x y s.1 lx ly _ _ n m).mp
      (h n m he) |>.2)⟩
  · rintro ⟨h₁,h₂⟩ n m he
    exact (printedSuccessorRho_decode D x y s.1 lx ly _ _ n m).mpr
      ⟨hNm.mp h₁ n m he,hPar.mpr h₂ n m he⟩

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open scoped Classical
noncomputable section

/-- The two raw enumerations live in one semantic atlas. No assertion
that the common letters have the same raw index is needed. -/
def pairDiagramSide {a : Ordinal.{u}} {D : DiagramSpec a}
    (x y : Diagram D) (right : Bool) : Diagram D :=
  if right then y else x

abbrev PairedAlphabetName {a : Ordinal.{u}} (D : DiagramSpec a) (r : Rank a) :=
  Bool × PrintedAlphabetName D r

def PairedAlphabetEq {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    {r : Rank a} (p q : PairedAlphabetName D r) : Prop :=
  AlphabetNameEq D (pairDiagramSide x y p.1) (pairDiagramSide x y q.1) p.2 q.2

def pairedAlphabetSetoid {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Diagram D) (r : Rank a) :
    Setoid (PairedAlphabetName D r) :=
  ⟨PairedAlphabetEq D x y,⟨fun p => alphabetNameEq_refl D L hc _ p.2,
    fun h => alphabetNameEq_symm D L hc h,fun h h' => alphabetNameEq_trans D L hc h h'⟩⟩

abbrev PairedSemanticAlphabet {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Diagram D) (r : Rank a) :=
  Quotient (pairedAlphabetSetoid D L hc x y r)

instance pairedSemanticAlphabet_countable {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Diagram D) (r : Rank a) :
    Countable (PairedSemanticAlphabet D L hc x y r) := by
  have : Countable (Rank a) := hc
  exact Quotient.mk_surjective.countable

def embedInPairAlphabet {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Diagram D) (r : Rank a) (right : Bool) :
    PrintedSemanticAlphabet D L hc (pairDiagramSide x y right) r ↪
      PairedSemanticAlphabet D L hc x y r where
  toFun := Quotient.map (fun p => (right,p)) (fun _ _ h => h)
  inj' := by
    intro p q
    refine Quotient.inductionOn₂ p q (fun p q hEq => Quotient.sound ?_)
    exact @Quotient.exact (PairedAlphabetName D r) (pairedAlphabetSetoid D L hc x y r)
      (right,p) (right,q) hEq

def pairedSemanticLift {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Diagram D) (r t : Rank a) (h : r.1 ≤ t.1) :
    PairedSemanticAlphabet D L hc x y r ↪ PairedSemanticAlphabet D L hc x y t where
  toFun := Quotient.map (fun p => (p.1,printedNameLift D r p.2 t h))
    (fun p q hp => (printedNameLift_preserves_reflects D _ _ r t h p.2 q.2).mpr hp)
  inj' := by
    intro p q
    refine Quotient.inductionOn₂ p q (fun p q hEq => Quotient.sound ?_)
    exact (printedNameLift_preserves_reflects D _ _ r t h p.2 q.2).mp (Quotient.exact hEq)

theorem pairedAlphabet_same_letter_iff {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (x y : Diagram D) (r : Rank a)
    (p q : PrintedAlphabetName D r) :
    (Quotient.mk (pairedAlphabetSetoid D L hc x y r) (false,p) =
      Quotient.mk (pairedAlphabetSetoid D L hc x y r) (true,q)) ↔ AlphabetNameEq D x y p q :=
  Quotient.eq

theorem pairedAlphabet_name_borel {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (p q : PairedAlphabetName D r) :
    MeasurableSet {d : Diagram D × Diagram D | PairedAlphabetEq D d.1 d.2 p q} := by
  have h (side : Bool) : Measurable (fun d : Diagram D × Diagram D => pairDiagramSide d.1 d.2 side) := by
    cases side
    · exact measurable_fst
    · exact measurable_snd
  exact (printedNameComparison_borel D L hc p.2 q.2).preimage ((h p.1).prodMk (h q.1))

/-- The pair atlas represents exactly the common and side-private
alphabet letters. For ranks below the split every class is
represented on both sides, and at the first nonmatching rank the
failure of one range is genuine. -/
theorem pairedAlphabet_rangeEq_iff_rosterEq {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {x y : Diagram D} {r : Rank a}
    (hP : Prefix D r.1 x y) :
    range (embedInPairAlphabet D L hc x y r false) =
      range (embedInPairAlphabet D L hc x y r true) ↔ rosterEq D x y r := by
  rw [← printedBothNameCounterparts_before_or_at D L hc hP]
  constructor
  · intro h
    constructor
    · intro p
      have h' : Quotient.mk (pairedAlphabetSetoid D L hc x y r) (false,p) ∈
          range (embedInPairAlphabet D L hc x y r true) := h ▸
        ⟨Quotient.mk (printedAlphabetSetoid D L hc x r) p,rfl⟩
      obtain ⟨z,hz⟩ := h'
      obtain ⟨q,rfl⟩ := Quotient.mk_surjective z
      exact ⟨q,(pairedAlphabet_same_letter_iff D L hc x y r p q).mp hz.symm⟩
    · intro q
      have h' : Quotient.mk (pairedAlphabetSetoid D L hc x y r) (true,q) ∈
          range (embedInPairAlphabet D L hc x y r false) := h.symm ▸
        ⟨Quotient.mk (printedAlphabetSetoid D L hc y r) q,rfl⟩
      obtain ⟨z,hz⟩ := h'
      obtain ⟨p,rfl⟩ := Quotient.mk_surjective z
      exact ⟨p,(pairedAlphabet_same_letter_iff D L hc x y r p q).mp hz⟩
  · rintro ⟨h₁,h₂⟩
    ext z
    constructor
    · rintro ⟨v,rfl⟩
      obtain ⟨p,rfl⟩ := Quotient.mk_surjective v
      obtain ⟨q,hq⟩ := h₁ p
      exact ⟨Quotient.mk (printedAlphabetSetoid D L hc y r) q,
        ((pairedAlphabet_same_letter_iff D L hc x y r p q).mpr hq).symm⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨q,rfl⟩ := Quotient.mk_surjective v
      obtain ⟨p,hp⟩ := h₂ q
      exact ⟨Quotient.mk (printedAlphabetSetoid D L hc x r) p,
        (pairedAlphabet_same_letter_iff D L hc x y r p q).mpr hp⟩

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section

/-- Enumerate an unbounded active set without repetition by selecting
the least active index above the last selection. The formula is
kept explicit so that Borel/relative clopen tests follow from
finite failure checks, not from an arbitrary choice of a bijection. -/
def nextActiveRoster {Z : Type*} (p : Z → ℕ → Prop)
    (unbounded : ∀ z k, ∃ n ≥ k, p z n) (z : Z) (k : ℕ) : ℕ :=
  Nat.find (unbounded z k)

theorem nextActiveRoster_isLeast {Z : Type*} (p : Z → ℕ → Prop)
    (unbounded : ∀ z k, ∃ n ≥ k, p z n) (z : Z) (k : ℕ) :
    IsLeast {n | k ≤ n ∧ p z n} (nextActiveRoster p unbounded z k) :=
  ⟨Nat.find_spec (unbounded z k),fun _ h => Nat.find_min' (unbounded z k) h⟩

def activeRosterIndex {Z : Type*} (p : Z → ℕ → Prop)
    (unbounded : ∀ z k, ∃ n ≥ k, p z n) (z : Z) : ℕ → ℕ
  | 0 => nextActiveRoster p unbounded z 0
  | n+1 => nextActiveRoster p unbounded z (activeRosterIndex p unbounded z n + 1)

theorem activeRosterIndex_strictMono {Z : Type*} (p : Z → ℕ → Prop)
    (unbounded : ∀ z k, ∃ n ≥ k, p z n) (z : Z) :
    StrictMono (activeRosterIndex p unbounded z) :=
  strictMono_nat_of_lt_succ (fun n =>
    (nextActiveRoster_isLeast p unbounded z (activeRosterIndex p unbounded z n+1)).1.1)

theorem activeRosterIndex_active {Z : Type*} (p : Z → ℕ → Prop)
    (unbounded : ∀ z k, ∃ n ≥ k, p z n) (z : Z) (n : ℕ) :
    p z (activeRosterIndex p unbounded z n) := by
  cases n with
  | zero => exact (nextActiveRoster_isLeast p unbounded z 0).1.2
  | succ n => exact (nextActiveRoster_isLeast p unbounded z
      (activeRosterIndex p unbounded z n+1)).1.2

theorem activeRosterIndex_enumerates {Z : Type*} (p : Z → ℕ → Prop)
    (unbounded : ∀ z k, ∃ n ≥ k, p z n) (z : Z) :
    range (activeRosterIndex p unbounded z) = {n | p z n} := by
  ext k
  constructor
  · rintro ⟨n,rfl⟩
    exact activeRosterIndex_active p unbounded z n
  · intro hk
    let e := activeRosterIndex p unbounded z
    have hE : ∀ n, n ≤ e n := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
          (activeRosterIndex_strictMono p unbounded z (Nat.lt_succ_self n)))
    have ht : ∃ n, k ≤ e n := ⟨k,hE k⟩
    let j := Nat.find ht
    have hj : k ≤ e j := Nat.find_spec ht
    refine ⟨j,le_antisymm ?_ hj⟩
    by_cases h0 : j = 0
    · change e j ≤ k
      rw [h0]
      exact (nextActiveRoster_isLeast p unbounded z 0).2 ⟨Nat.zero_le _,hk⟩
    · obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hPrev : e n < k := lt_of_not_ge (Nat.find_min ht
        (show n < Nat.find ht from by simpa only [← hn] using Nat.lt_succ_self n))
      change e j ≤ k
      rw [hn]
      exact (nextActiveRoster_isLeast p unbounded z (e n+1)).2 ⟨hPrev,hk⟩

theorem nextActiveRoster_eq_iff {Z : Type*} (p : Z → ℕ → Prop)
    (unbounded : ∀ z k, ∃ n ≥ k, p z n) (z : Z) (k n : ℕ) :
    nextActiveRoster p unbounded z k = n ↔
      k ≤ n ∧ p z n ∧ ∀ j < n, ¬ (k ≤ j ∧ p z j) := by
  rw [nextActiveRoster,Nat.find_eq_iff]
  tauto

theorem activeRosterIndex_borel_fibres {Z : Type*} [MeasurableSpace Z]
    (p : Z → ℕ → Prop) (unbounded : ∀ z k, ∃ n ≥ k, p z n)
    (hB : ∀ n, MeasurableSet {z | p z n}) :
    ∀ n i, MeasurableSet {z | activeRosterIndex p unbounded z n = i} := by
  classical
  have hNext (k i : ℕ) : MeasurableSet {z | nextActiveRoster p unbounded z k = i} := by
    have h₁ : MeasurableSet {z : Z | k ≤ i ∧ p z i} := by
      by_cases hi : k ≤ i
      · simpa only [hi,true_and] using hB i
      · simp [hi]
    have h₂ (j : Fin i) : MeasurableSet {z : Z | ¬ (k ≤ j.1 ∧ p z j.1)} := by
      by_cases hj : k ≤ j.1
      · simp only [hj,true_and]
        exact (hB j.1).compl
      · simp [hj]
    have heq : {z | nextActiveRoster p unbounded z k = i} =
        {z | k ≤ i ∧ p z i} ∩ ⋂ j : Fin i, {z | ¬ (k ≤ j.1 ∧ p z j.1)} := by
      ext z
      rw [mem_ofPred_eq,nextActiveRoster_eq_iff]
      constructor
      · rintro ⟨hk,hi,h⟩
        exact ⟨⟨hk,hi⟩,mem_iInter.mpr (fun j => h _ j.2)⟩
      · rintro ⟨⟨hk,hi⟩,h⟩
        exact ⟨hk,hi,fun j hj => mem_iInter.mp h ⟨j,hj⟩⟩
    rw [heq]
    exact h₁.inter (MeasurableSet.iInter h₂)
  intro n
  induction n with
  | zero => exact hNext 0
  | succ n ih =>
    intro i
    have heq : {z | activeRosterIndex p unbounded z (n+1) = i} =
        ⋃ k, {z | activeRosterIndex p unbounded z n = k} ∩
          {z | nextActiveRoster p unbounded z (k+1) = i} := by
      ext z
      constructor
      · intro h
        exact mem_iUnion.mpr ⟨activeRosterIndex p unbounded z n,rfl,h⟩
      · intro h
        obtain ⟨k,hk,hi⟩ := mem_iUnion.mp h
        change nextActiveRoster p unbounded z (activeRosterIndex p unbounded z n+1) = i
        exact hk.symm ▸ hi
    rw [heq]
    exact MeasurableSet.iUnion fun k => (ih k).inter (hNext (k+1) i)

theorem activeRosterIndex_eq_of_same_active {Z : Type*} (p : Z → ℕ → Prop)
    (unbounded : ∀ z k, ∃ n ≥ k, p z n) {x y : Z}
    (h : ∀ n, p x n ↔ p y n) (n : ℕ) :
    activeRosterIndex p unbounded x n = activeRosterIndex p unbounded y n := by
  have hNext (k : ℕ) : nextActiveRoster p unbounded x k = nextActiveRoster p unbounded y k :=
    le_antisymm ((nextActiveRoster_isLeast p unbounded x k).2
      ⟨(nextActiveRoster_isLeast p unbounded y k).1.1,(h _).mpr (nextActiveRoster_isLeast p unbounded y k).1.2⟩)
      ((nextActiveRoster_isLeast p unbounded y k).2
        ⟨(nextActiveRoster_isLeast p unbounded x k).1.1,(h _).mp (nextActiveRoster_isLeast p unbounded x k).1.2⟩)
  induction n with
  | zero => exact hNext 0
  | succ n ih =>
    simp only [activeRosterIndex,ih,hNext]

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Topology MeasureTheory
open scoped Classical
noncomputable section

/-- The first raw occurrence gives an exact bijection with semantic
letters, not an arbitrary injection that may miss finite alphabets. -/
def firstOccurrenceAlphabetEquiv {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a}
    (enum : ℕ → PrintedAlphabetName D r) (hEnum : Surjective enum) (x : Diagram D) :
    {i : ℕ // firstAlphabetOccurrence D L hc enum x i = i} ≃
      PrintedSemanticAlphabet D L hc x r :=
  Equiv.ofBijective (fun i => Quotient.mk (printedAlphabetSetoid D L hc x r) (enum i.1)) (by
    constructor
    · intro i j he
      apply Subtype.ext
      exact i.2 ▸ j.2 ▸ (firstAlphabetOccurrence_eq_iff D L hc enum x i.1 j.1).mpr
        (Quotient.exact he)
    · intro q
      obtain ⟨p,rfl⟩ := Quotient.mk_surjective q
      obtain ⟨i,rfl⟩ := hEnum p
      exact ⟨⟨firstAlphabetOccurrence D L hc enum x i,
        firstAlphabetOccurrence_idempotent D L hc enum x i⟩,
        Quotient.sound (firstAlphabetOccurrence_spec D L hc enum x i)⟩)

abbrev NumberedSuccessorBody := ℕ × List ℕ × List (ℕ × ℕ × List ℕ)

def numberedLowerNames (p : NumberedSuccessorBody) : List ℕ :=
  p.2.2.map Prod.fst

def numberedUpperNames (p : NumberedSuccessorBody) : List ℕ :=
  p.2.1 ++ p.2.2.flatMap (fun t => t.2.2)

theorem numberedSuccessorBody_infinite : Infinite NumberedSuccessorBody :=
  Infinite.of_injective (fun n : ℕ => (n,[],[]) : ℕ → NumberedSuccessorBody)
    (fun _ _ h => congrArg Prod.fst h)

def fixedNumberedSuccessorBodies : ℕ ≃ NumberedSuccessorBody := by
  let _ := numberedSuccessorBody_infinite
  let _ := Denumerable.ofEncodableOfInfinite NumberedSuccessorBody
  exact (Denumerable.eqv NumberedSuccessorBody).symm

/-- A printed finite successor body, after duplicate alphabet names
are removed. Lower names are used only as triple keys and must be
pairwise different; repeated letters in main and retained words are
deliberately allowed. The parent is fixed externally for this fiber. -/
def LegalNumberedSuccessorBody {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) (p : NumberedSuccessorBody) : Prop :=
  (numberedLowerNames p).Nodup ∧
    (∀ i ∈ numberedLowerNames p, firstAlphabetOccurrence D L hc enS x i = i) ∧
    ∀ j ∈ numberedUpperNames p, firstAlphabetOccurrence D L hc enR x j = j

theorem LegalNumberedSuccessorBody_borel {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    (p : NumberedSuccessorBody) :
    MeasurableSet {x | LegalNumberedSuccessorBody D L hc s r enS enR x p} := by
  by_cases hN : (numberedLowerNames p).Nodup
  · have hE : {x | LegalNumberedSuccessorBody D L hc s r enS enR x p} =
        (⋂ i : {i // i ∈ numberedLowerNames p}, {x | firstAlphabetOccurrence D L hc enS x i.1 = i.1}) ∩
          ⋂ j : {j // j ∈ numberedUpperNames p}, {x | firstAlphabetOccurrence D L hc enR x j.1 = j.1} := by
      ext x
      simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,LegalNumberedSuccessorBody,hN,true_and,
        Subtype.forall]
    rw [hE]
    exact (MeasurableSet.iInter (fun i : {i : ℕ // i ∈ numberedLowerNames p} => (firstAlphabetOccurrence_borel D L hc enS _)
      (measurableSet_singleton i.1))).inter
      (MeasurableSet.iInter (fun j : {j : ℕ // j ∈ numberedUpperNames p} => (firstAlphabetOccurrence_borel D L hc enR _)
      (measurableSet_singleton j.1)))
  · have hE : {x | LegalNumberedSuccessorBody D L hc s r enS enR x p} = ∅ := by
      ext x
      simp [LegalNumberedSuccessorBody,hN]
    rw [hE]
    exact MeasurableSet.empty

theorem legalNumberedSuccessorBody_const_on_generic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    {x y : Diagram D} (hx : x ∈ printedGenericDiagrams D) (hy : y ∈ printedGenericDiagrams D)
    (p : NumberedSuccessorBody) :
    LegalNumberedSuccessorBody D L hc s r enS enR x p ↔
      LegalNumberedSuccessorBody D L hc s r enS enR y p := by
  unfold LegalNumberedSuccessorBody
  simp only [firstAlphabetOccurrence_constant_on_generic D L hc enS x y hx hy,
    firstAlphabetOccurrence_constant_on_generic D L hc enR x y hx hy]

theorem legalNumberedSuccessorBody_unbounded {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) (k : ℕ) :
    ∃ n ≥ k, LegalNumberedSuccessorBody D L hc s r enS enR x (fixedNumberedSuccessorBodies n) := by
  let f := fixedNumberedSuccessorBodies
  have hInf : (range (fun m : ℕ => f.symm (m,[],[]))).Infinite :=
    Set.infinite_range_of_injective (fun _ _ h => congrArg Prod.fst (f.symm.injective h))
  obtain ⟨n,hn,hk⟩ := hInf.exists_gt k
  obtain ⟨m,rfl⟩ := hn
  refine ⟨_,hk.le,?_⟩
  change LegalNumberedSuccessorBody D L hc s r enS enR x (f (f.symm (m,[],[])))
  simp [LegalNumberedSuccessorBody,numberedLowerNames,numberedUpperNames]

/-- The physical successor roster in each specified parent fiber
has a Borel enumeration of exactly the admissible finite bodies.
On the generic subspace, its finite integer code is independent
of the input; the actual payloads still read the input letters. -/
def successorBodyRoster {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) (n : ℕ) : NumberedSuccessorBody :=
  fixedNumberedSuccessorBodies (activeRosterIndex
    (fun x i => LegalNumberedSuccessorBody D L hc s r enS enR x (fixedNumberedSuccessorBodies i))
    (legalNumberedSuccessorBody_unbounded D L hc s r enS enR) x n)

theorem successorBodyRoster_bijective {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) :
    Injective (successorBodyRoster D L hc s r enS enR x) ∧
      range (successorBodyRoster D L hc s r enS enR x) =
        {p | LegalNumberedSuccessorBody D L hc s r enS enR x p} := by
  let p := fun x i => LegalNumberedSuccessorBody D L hc s r enS enR x (fixedNumberedSuccessorBodies i)
  let unb := legalNumberedSuccessorBody_unbounded D L hc s r enS enR
  exact ⟨fixedNumberedSuccessorBodies.injective.comp (activeRosterIndex_strictMono p unb x).injective,
    Set.ext (fun b => by
      constructor
      · rintro ⟨n,rfl⟩
        exact activeRosterIndex_active p unb x n
      · intro h
        have he : fixedNumberedSuccessorBodies.symm b ∈ {i | p x i} := by
          change LegalNumberedSuccessorBody D L hc s r enS enR x
            (fixedNumberedSuccessorBodies (fixedNumberedSuccessorBodies.symm b))
          change LegalNumberedSuccessorBody D L hc s r enS enR x b at h
          simpa only [Equiv.apply_symm_apply] using h
        rw [← activeRosterIndex_enumerates p unb x] at he
        obtain ⟨n,hn⟩ := he
        exact ⟨n,show fixedNumberedSuccessorBodies (activeRosterIndex p unb x n) = b from
          hn.symm ▸ fixedNumberedSuccessorBodies.apply_symm_apply b⟩)⟩

theorem successorBodyRoster_borel_fibres {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    (n : ℕ) (b : NumberedSuccessorBody) :
    MeasurableSet {x | successorBodyRoster D L hc s r enS enR x n = b} := by
  let p := fun x i => LegalNumberedSuccessorBody D L hc s r enS enR x (fixedNumberedSuccessorBodies i)
  let unb := legalNumberedSuccessorBody_unbounded D L hc s r enS enR
  have hE : {x | successorBodyRoster D L hc s r enS enR x n = b} =
      {x | activeRosterIndex p unb x n = fixedNumberedSuccessorBodies.symm b} := by
    ext x
    exact fixedNumberedSuccessorBodies.eq_symm_apply.symm
  rw [hE]
  exact activeRosterIndex_borel_fibres p unb
    (fun i => LegalNumberedSuccessorBody_borel D L hc s r enS enR _) n _

theorem successorBodyRoster_constant_on_generic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    {x y : Diagram D} (hx : x ∈ printedGenericDiagrams D) (hy : y ∈ printedGenericDiagrams D)
    (n : ℕ) :
    successorBodyRoster D L hc s r enS enR x n = successorBodyRoster D L hc s r enS enR y n := by
  unfold successorBodyRoster
  apply congrArg fixedNumberedSuccessorBodies
  exact activeRosterIndex_eq_of_same_active _ _
    (fun i => legalNumberedSuccessorBody_const_on_generic D L hc s r enS enR hx hy _) n

/-- A bottom roster uses the one-element prefix type. At a limit use
the full type of finite paths (lists of child slots), not a selected
set of branches or a fixed depth. -/
abbrev NumberedWordBody (Prefix : Type*) := Prefix × ℕ × List ℕ

def fixedNumberedWordBodies (Prefix : Type*) [Countable Prefix] [Nonempty Prefix] :
    ℕ ≃ NumberedWordBody Prefix := by
  let p : Prefix := Classical.choice inferInstance
  have : Infinite (NumberedWordBody Prefix) :=
    Infinite.of_injective (fun n : ℕ => (p,n,[]) : ℕ → NumberedWordBody Prefix)
      (fun _ _ h => congrArg (fun q => q.2.1) h)
  let _ := Classical.choice (nonempty_denumerable (NumberedWordBody Prefix))
  exact (Denumerable.eqv (NumberedWordBody Prefix)).symm

def LegalNumberedWordBody {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a}
    (enum : ℕ → PrintedAlphabetName D r) {P : Type*}
    (x : Diagram D) (b : NumberedWordBody P) : Prop :=
  ∀ i ∈ b.2.2, firstAlphabetOccurrence D L hc enum x i = i

theorem legalNumberedWordBody_unbounded {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a}
    (enum : ℕ → PrintedAlphabetName D r) (P : Type*) [Countable P] [Nonempty P]
    (x : Diagram D) (k : ℕ) :
    ∃ n ≥ k, LegalNumberedWordBody D L hc enum x (fixedNumberedWordBodies P n) := by
  let p : P := Classical.choice inferInstance
  let f := fixedNumberedWordBodies P
  have hInf : (range (fun m : ℕ => f.symm (p,m,[]))).Infinite :=
    Set.infinite_range_of_injective (fun _ _ h => congrArg (fun q => q.2.1) (f.symm.injective h))
  obtain ⟨n,hn,hk⟩ := hInf.exists_gt k
  obtain ⟨m,rfl⟩ := hn
  refine ⟨_,hk.le,?_⟩
  change LegalNumberedWordBody D L hc enum x (f (f.symm (p,m,[])))
  simp [LegalNumberedWordBody]

theorem LegalNumberedWordBody_borel {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a}
    (enum : ℕ → PrintedAlphabetName D r) {P : Type*} (b : NumberedWordBody P) :
    MeasurableSet {x | LegalNumberedWordBody D L hc enum x b} := by
  have hE : {x | LegalNumberedWordBody D L hc enum x b} =
      ⋂ i : {i // i ∈ b.2.2}, {x | firstAlphabetOccurrence D L hc enum x i.1 = i.1} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter,LegalNumberedWordBody,Subtype.forall]
  rw [hE]
  exact MeasurableSet.iInter (fun i : {i : ℕ // i ∈ b.2.2} =>
    (firstAlphabetOccurrence_borel D L hc enum i.1) (measurableSet_singleton i.1))

/-- Genuine ranked output-body catalog at bottom and limit: no
restriction to the generic raw source is needed for Borel fibers. -/
def printedWordBodyRoster {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (enum : ℕ → PrintedAlphabetName D r)
    (P : Type*) [Countable P] [Nonempty P] (x : Diagram D) (n : ℕ) : NumberedWordBody P :=
  fixedNumberedWordBodies P (activeRosterIndex
    (fun x i => LegalNumberedWordBody D L hc enum x (fixedNumberedWordBodies P i))
    (legalNumberedWordBody_unbounded D L hc enum P) x n)

theorem printedWordBodyRoster_bijective {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a}
    (enum : ℕ → PrintedAlphabetName D r) (P : Type*) [Countable P] [Nonempty P]
    (x : Diagram D) :
    Injective (printedWordBodyRoster D L hc enum P x) ∧
      range (printedWordBodyRoster D L hc enum P x) =
        {p | LegalNumberedWordBody D L hc enum x p} := by
  let f := fixedNumberedWordBodies P
  let p := fun x i => LegalNumberedWordBody D L hc enum x (f i)
  let unb := legalNumberedWordBody_unbounded D L hc enum P
  refine ⟨f.injective.comp (activeRosterIndex_strictMono p unb x).injective,?_⟩
  ext b
  constructor
  · rintro ⟨n,rfl⟩
    exact activeRosterIndex_active p unb x n
  · intro h
    have he : f.symm b ∈ {i | p x i} := by
      change LegalNumberedWordBody D L hc enum x b at h
      change LegalNumberedWordBody D L hc enum x (f (f.symm b))
      simpa only [Equiv.apply_symm_apply] using h
    rw [← activeRosterIndex_enumerates p unb x] at he
    obtain ⟨n,hn⟩ := he
    exact ⟨n,show f (activeRosterIndex p unb x n) = b from hn.symm ▸ f.apply_symm_apply b⟩

theorem printedWordBodyRoster_borel_fibres {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a}
    (enum : ℕ → PrintedAlphabetName D r) (P : Type*) [Countable P] [Nonempty P]
    (n : ℕ) (b : NumberedWordBody P) :
    MeasurableSet {x | printedWordBodyRoster D L hc enum P x n = b} := by
  let f := fixedNumberedWordBodies P
  let p := fun x i => LegalNumberedWordBody D L hc enum x (f i)
  let unb := legalNumberedWordBody_unbounded D L hc enum P
  have hE : {x | printedWordBodyRoster D L hc enum P x n = b} =
      {x | activeRosterIndex p unb x n = f.symm b} := by
    ext x
    exact f.eq_symm_apply.symm
  rw [hE]
  exact activeRosterIndex_borel_fibres p unb (fun i => LegalNumberedWordBody_borel D L hc enum _) n _

theorem printedWordBodyRoster_constant_on_generic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a}
    (enum : ℕ → PrintedAlphabetName D r) (P : Type*) [Countable P] [Nonempty P]
    {x y : Diagram D} (hx : x ∈ printedGenericDiagrams D) (hy : y ∈ printedGenericDiagrams D)
    (n : ℕ) :
    printedWordBodyRoster D L hc enum P x n = printedWordBodyRoster D L hc enum P y n := by
  unfold printedWordBodyRoster
  apply congrArg (fixedNumberedWordBodies P)
  exact activeRosterIndex_eq_of_same_active _ _
    (fun i => by simp only [LegalNumberedWordBody,
      firstAlphabetOccurrence_constant_on_generic D L hc enum x y hx hy]) n

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section
structure CountableFieldRead {Z : Type u} [MeasurableSpace Z] [TopologicalSpace Z]
    (G : Set Z) {A : Type v} (f : Z → A) : Prop where
  b : ∀ a, MeasurableSet {x | f x = a}
  c : ∀ a, IsClopen {x : G | f x.1 = a}

theorem CountableFieldRead.const {Z : Type u} [MeasurableSpace Z] [TopologicalSpace Z]
    (G : Set Z) {A : Type v} (a : A) : CountableFieldRead G (fun _ : Z => a) := by
  constructor <;> intro j <;> by_cases h : a = j <;> simp [h,isClopen_empty,isClopen_univ]

theorem CountableFieldRead.bind {Z : Type u} [MeasurableSpace Z] [TopologicalSpace Z]
    {G : Set Z} {A : Type v} {Y : Type w} [Countable A] [Countable Y]
    {f : Z → A} {g : A → Z → Y} (hf : CountableFieldRead G f)
    (hg : ∀ a, CountableFieldRead G (g a)) : CountableFieldRead G (fun z => g (f z) z) := by
  have hEq {U : Type u} (t : U → Z) (j : Y) :
      {x : U | g (f (t x)) (t x) = j} =
        ⋃ i, {x | f (t x) = i} ∩ {x | g i (t x) = j} := by
    ext x
    simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
    exact ⟨fun h => ⟨f (t x),rfl,h⟩,fun ⟨i,he,h⟩ => he.symm ▸ h⟩
  have hO (j : Y) : IsOpen {x : G | g (f x.1) x.1 = j} := by
    rw [hEq Subtype.val]
    exact isOpen_iUnion fun i => (hf.c i).2.inter ((hg i).c j).2
  refine ⟨?_,fun j => ⟨isOpen_compl_iff.mp ?_,hO j⟩⟩
  · intro j
    have he := hEq (id : Z → Z) j
    simp only [id_eq] at he
    rw [he]
    exact MeasurableSet.iUnion fun i => (hf.b i).inter ((hg i).b j)
  · rw [show {x : G | g (f x.1) x.1 = j}ᶜ =
      ⋃ k : {k : Y // k ≠ j}, {x : G | g (f x.1) x.1 = k.1} by
        ext x
        simp only [mem_compl_iff,mem_ofPred_eq,mem_iUnion]
        exact ⟨fun h => ⟨⟨_,h⟩,rfl⟩,fun ⟨k,he⟩ => he.symm ▸ k.2⟩]
    exact isOpen_iUnion fun k => hO k.1

theorem CountableFieldRead.map {Z : Type u} [MeasurableSpace Z] [TopologicalSpace Z]
    {G : Set Z} {A : Type v} {Y : Type w} [Countable A] [Countable Y]
    {f : Z → A} (hf : CountableFieldRead G f) (g : A → Y) :
    CountableFieldRead G (g ∘ f) :=
  hf.bind (fun a => CountableFieldRead.const G (g a))

theorem CountableFieldRead.pair {Z : Type u} [MeasurableSpace Z] [TopologicalSpace Z]
    {G : Set Z} {A : Type v} {Y : Type w} [Countable A] [Countable Y]
    {f : Z → A} {g : Z → Y} (hf : CountableFieldRead G f) (hg : CountableFieldRead G g) :
    CountableFieldRead G (fun z => (f z,g z)) :=
  hf.bind (fun a => hg.map (Prod.mk a))

theorem CountableFieldRead.listMap {Z : Type u} {I : Type v} {A : Type w}
    [MeasurableSpace Z] [TopologicalSpace Z] [Countable A]
    {G : Set Z} {f : I → Z → A} (hf : ∀ i, CountableFieldRead G (f i)) (l : List I) :
    CountableFieldRead G (fun z => l.map (fun i => f i z)) := by
  induction l with
  | nil => exact CountableFieldRead.const G []
  | cons i l ih =>
    exact ((hf i).pair ih).map (fun p => p.1 :: p.2)


theorem CountableFieldRead.of_fixed_on {Z : Type u} {A : Type v}
    [MeasurableSpace Z] [TopologicalSpace Z] {G : Set Z}
    (f : Z → A) (hB : ∀ j, MeasurableSet {x | f x = j})
    (hG : ∀ x y : G, f x.1 = f y.1) :
    CountableFieldRead G f := by
  refine ⟨hB,fun j => ?_⟩
  by_cases h : ∃ x : G, f x.1 = j
  · obtain ⟨x,hx⟩ := h
    have he : {y : G | f y.1 = j} = univ := by
      ext y
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      exact (hG y x).trans hx
    rw [he]
    exact isClopen_univ
  · rw [show {y : G | f y.1 = j} = ∅ from
      eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x,hx⟩)]
    exact isClopen_empty

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal MeasureTheory
open scoped Classical
noncomputable section

/-- A fixed raw enumerator for every syntactic alphabet. Semantic
duplicates are removed by first occurrence when a body is selected. -/
structure PrintedAlphabetEnumerators {a : Ordinal.{u}} (D : DiagramSpec a) where
  read : ∀ r, ℕ → PrintedAlphabetName D r
  onto : ∀ r, Surjective (read r)

theorem printedAlphabetEnumerators_exist {a : Ordinal.{u}} (D : DiagramSpec a)
    (hc : Countable (Iio a)) : Nonempty (PrintedAlphabetEnumerators D) := by
  have : Countable (Rank a) := hc
  have h (r : Rank a) : ∃ f : ℕ → PrintedAlphabetName D r, Surjective f := by
    have : Nonempty (PrintedAlphabetName D r) := ⟨.dummy r⟩
    exact exists_surjective_nat _
  choose read onto using h
  exact ⟨⟨read,onto⟩⟩

/-- Literal finite label and word of an enumerated output vertex.
The word carries typed raw occurrence names, whose semantic meaning
is interpreted by the already constructed rank alphabets. -/
structure PrintedRenderedOutput {a : Ordinal.{u}} (D : DiagramSpec a) (r : Rank a) where
  label : List ℕ
  word : List (PrintedAlphabetName D r)

instance printedRenderedOutput_countable {a : Ordinal.{u}} (D : DiagramSpec a)
    [Countable (Rank a)] (r : Rank a) : Countable (PrintedRenderedOutput D r) :=
  Function.Injective.countable (f := fun q => (q.label,q.word)) (fun p q h => by
    cases p
    cases q
    cases Prod.mk.inj h with
    | intro h₁ h₂ =>
      cases h₁
      cases h₂
      rfl)

def renderPrintedBottom {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a}
    (enum : PrintedAlphabetEnumerators D) (b : NumberedWordBody Unit) : PrintedRenderedOutput D r :=
  ⟨[b.2.1,b.2.2.length],b.2.2.map (enum.read r)⟩

def renderPrintedSuccessor {a : Ordinal.{u}} {D : DiagramSpec a} {r s : Rank a}
    (enum : PrintedAlphabetEnumerators D) (h : printedAllowsMarker D r s)
    (b : NumberedSuccessorBody) (parentLabel : List ℕ) (liftedParent : List (PrintedAlphabetName D r)) :
    PrintedRenderedOutput D r :=
  ⟨[b.1,parentLabel.length,liftedParent.length,b.2.1.length,b.2.2.length] ++
    parentLabel ++ b.2.2.flatMap (fun t => [t.2.1,t.2.2.length]),
   liftedParent ++ b.2.1.map (enum.read r) ++ b.2.2.flatMap
     (fun t => .marker h (enum.read s t.1) :: t.2.2.map (enum.read r))⟩

def renderPrintedLimit {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a}
    (enum : PrintedAlphabetEnumerators D) (b : NumberedWordBody (List ℕ))
    (oldLabels : List (List ℕ)) (oldWords : List (List (PrintedAlphabetName D r))) :
    PrintedRenderedOutput D r :=
  ⟨[b.2.1,b.2.2.length,b.1.length] ++ oldLabels.flatMap (fun l => l.length :: l),
    oldWords.flatten ++ b.2.2.map (enum.read r)⟩

def renderedFinitePrefixNode
    (p : List ℕ) (i : Fin p.length) (code : ∀ n, (Fin (n+1) → ℕ) ≃ ℕ) : ℕ :=
  code i.1 (fun j => p[j.1]'(j.2.trans_le (Nat.succ_le_of_lt i.2)))

private def renderPrintedAtStep {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (enum : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) (r : Rank a)
    (prev : ∀ q : Before r, ℕ → PrintedRenderedOutput (printedDiagramSpec S) q.1)
    (n : ℕ) (shape : {sh : Shape r // (printedDiagramSpec S).shape r = sh}) :
    PrintedRenderedOutput (printedDiagramSpec S) r :=
  let D := printedDiagramSpec S
  let A := (printedDiagramAddressData S).atlas
  match shape with
  | ⟨.base _,_⟩ => renderPrintedBottom enum (printedWordBodyRoster D L hc (enum.read r) Unit x n)
  | ⟨.successor s hr p,hs⟩ =>
    let body := successorBodyRoster D L hc s.1 r (enum.read s.1) (enum.read r) x (A.slot r n)
    let parentData : List ℕ × List (PrintedAlphabetName D r) :=
      match p with
      | none => ([],[])
      | some k =>
        let old := prev k.rank (k.parent n)
        (old.label,old.word.map (fun e => printedNameLift D k.rank.1 e r k.rank.2.le))
    let hs' : D.shape r = .successor s hr p := hs
    renderPrintedSuccessor enum (show printedAllowsMarker D r s.1 from by
      rw [printedAllowsMarker,hs']) body parentData.1 parentData.2
  | ⟨.limit _ ladder code,_⟩ =>
    let b := printedWordBodyRoster D L hc (enum.read r) (List ℕ) x n
    let old (j : Fin b.1.length) := prev (ladder j.1) (renderedFinitePrefixNode b.1 j code)
    let labels := List.ofFn (fun j => (old j).label)
    let words := List.ofFn (fun j => (old j).word.map
      (fun e => printedNameLift D (ladder j.1).1 e r (ladder j.1).2.le))
    renderPrintedLimit enum b labels words

/-- The ACTUAL output record enumerated at every rank and every
standard ordinal-roster slot. The final child slot selects the
body at an address node; its parent data are read by the scheduled
earlier parent. At a limit the entire finite initial path is read
through the already built earlier ladder rows. -/
def renderedPrintedOutput {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (enum : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (n : ℕ) :
    PrintedRenderedOutput (printedDiagramSpec S) r :=
  (InvImage.wf (fun q : Rank a => q.1) wellFounded_lt).fix
    (C := fun r => ℕ → PrintedRenderedOutput (printedDiagramSpec S) r)
    (fun t rec i => renderPrintedAtStep S hc enum x t (fun q => rec q.1 q.2) i
      ⟨(printedDiagramSpec S).shape t,rfl⟩) r n

theorem renderedPrintedOutput_unfold {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (enum : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (x : Diagram (printedDiagramSpec S)) (r : Rank a) (n : ℕ) :
    renderedPrintedOutput S hc enum x r n =
      renderPrintedAtStep S hc enum x r
        (fun q => renderedPrintedOutput S hc enum x q.1) n ⟨(printedDiagramSpec S).shape r,rfl⟩ := by
  conv_lhs => unfold renderedPrintedOutput
  rw [WellFounded.fix_eq]
  rfl

private theorem measuredFibres_branch {Z I B : Type*} [MeasurableSpace Z] [Countable I]
    (f : Z → I) (hf : ∀ i, MeasurableSet {z | f z = i})
    (g : I → Z → B) (hg : ∀ i b, MeasurableSet {z | g i z = b}) (b : B) :
    MeasurableSet {z | g (f z) z = b} := by
  have heq : {z | g (f z) z = b} = ⋃ i, {z | f z = i} ∩ {z | g i z = b} := by
    ext z
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨f z,rfl,h⟩
    · intro h
      obtain ⟨i,he,hh⟩ := mem_iUnion.mp h
      change g (f z) z = b
      rw [he]
      exact hh
  rw [heq]
  exact MeasurableSet.iUnion (fun i => (hf i).inter (hg i b))

private theorem measuredFibres_fixed_map {Z I B : Type*} [MeasurableSpace Z] [Countable I]
    (f : Z → I) (hf : ∀ i, MeasurableSet {z | f z = i}) (g : I → B) (b : B) :
    MeasurableSet {z | g (f z) = b} := by
  apply measuredFibres_branch f hf (fun i _ => g i)
  intro i v
  by_cases h : g i = v <;> simp [h]

private theorem measuredFibres_pi {Z I : Type*} {B : I → Type*}
    [MeasurableSpace Z] [Countable I]
    (f : ∀ i, Z → B i) (hf : ∀ i b, MeasurableSet {z | f i z = b})
    (b : ∀ i, B i) : MeasurableSet {z | (fun i => f i z) = b} := by
  have h : {z | (fun i => f i z) = b} = ⋂ i, {z | f i z = b i} := by
    ext z
    exact ⟨fun h => mem_iInter.mpr (fun i => congrFun h i),
      fun h => funext (fun i => mem_iInter.mp h i)⟩
  rw [h]
  exact MeasurableSet.iInter (fun i => hf i (b i))

/-- Full Borel recursion for the finite output record skeleton. At a
limit dependences on earlier charts are enumerated only AFTER the
finite initial path is chosen. This is a countable branch of finite
queries, not a uniform bound on prefix lengths. -/
theorem renderedPrintedOutput_borel_fibres {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (enum : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (n : ℕ) (b : PrintedRenderedOutput (printedDiagramSpec S) r) :
    MeasurableSet {x | renderedPrintedOutput S hc enum x r n = b} := by
  let D := printedDiagramSpec S
  have : Countable (Rank a) := hc
  induction r using (InvImage.wf (fun q : Rank a => q.1) wellFounded_lt).induction generalizing n with
  | h r ih =>
    have hE :
        {x | renderedPrintedOutput S hc enum x r n = b} =
        {x | renderPrintedAtStep S hc enum x r (fun q => renderedPrintedOutput S hc enum x q.1)
          n ⟨D.shape r,rfl⟩ = b} := by
      ext x
      rw [mem_ofPred_eq,mem_ofPred_eq,renderedPrintedOutput_unfold]
    rw [hE]
    suffices hRec : ∀ shape : {sh : Shape r // D.shape r = sh},
        MeasurableSet {x | renderPrintedAtStep S hc enum x r
          (fun q => renderedPrintedOutput S hc enum x q.1) n shape = b} from hRec _
    intro ⟨sh,hSh⟩
    cases sh with
    | base hZ =>
      exact measuredFibres_fixed_map
        (fun x => printedWordBodyRoster D L hc (enum.read r) Unit x n)
        (printedWordBodyRoster_borel_fibres D L hc (enum.read r) Unit n)
        (renderPrintedBottom enum) b

    | successor s hs parent =>
      let slot := (printedDiagramAddressData S).atlas.slot r n
      let hMark : printedAllowsMarker D r s.1 := by rw [printedAllowsMarker,hSh]
      cases parent with
      | none =>
        exact measuredFibres_fixed_map
          (fun x => successorBodyRoster D L hc s.1 r (enum.read s.1) (enum.read r) x slot)
          (successorBodyRoster_borel_fibres D L hc s.1 r (enum.read s.1) (enum.read r) slot)
          (fun body => renderPrintedSuccessor enum hMark body [] []) b
      | some k =>
        apply measuredFibres_branch
          (fun x => successorBodyRoster D L hc s.1 r (enum.read s.1) (enum.read r) x slot)
          (successorBodyRoster_borel_fibres D L hc s.1 r (enum.read s.1) (enum.read r) slot)
          (fun body x =>
            let q := renderedPrintedOutput S hc enum x k.rank.1 (k.parent n)
            renderPrintedSuccessor enum hMark body q.label
              (q.word.map (fun p => printedNameLift D k.rank.1 p r k.rank.2.le)))
        intro body value
        exact measuredFibres_fixed_map
          (fun x => renderedPrintedOutput S hc enum x k.rank.1 (k.parent n))
          (ih k.rank.1 k.rank.2 (k.parent n))
          (fun q => renderPrintedSuccessor enum hMark body q.label
            (q.word.map (fun p => printedNameLift D k.rank.1 p r k.rank.2.le))) value
    | limit hl ladder code =>
      apply measuredFibres_branch
        (fun x => printedWordBodyRoster D L hc (enum.read r) (List ℕ) x n)
        (printedWordBodyRoster_borel_fibres D L hc (enum.read r) (List ℕ) n)
        (fun body x =>
          let q (j : Fin body.1.length) :=
            renderedPrintedOutput S hc enum x (ladder j.1).1 (renderedFinitePrefixNode body.1 j code)
          renderPrintedLimit enum body (List.ofFn (fun j => (q j).label))
            (List.ofFn (fun j => (q j).word.map
              (fun e => printedNameLift D (ladder j.1).1 e r (ladder j.1).2.le))))
      intro body value
      exact measuredFibres_fixed_map
        (fun x (j : Fin body.1.length) =>
          renderedPrintedOutput S hc enum x (ladder j.1).1 (renderedFinitePrefixNode body.1 j code))
        (measuredFibres_pi _ (fun j => ih (ladder j.1).1 (ladder j.1).2
          (renderedFinitePrefixNode body.1 j code)))
        (fun q : ∀ j : Fin body.1.length, PrintedRenderedOutput D (ladder j.1).1 =>
          renderPrintedLimit enum body (List.ofFn (fun j => (q j).label))
            (List.ofFn (fun j => (q j).word.map
              (fun e => printedNameLift D (ladder j.1).1 e r (ladder j.1).2.le)))) value

/-- On distinct raw input rosters every finite named output skeleton
is fixed by the printed catalogue and address schedule. It is the
subsequent finite row/letter readings, not arbitrary names chosen by
the enumeration, that change continuously with the input. -/
theorem renderedPrintedOutput_const_on_generic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (enum : PrintedAlphabetEnumerators (printedDiagramSpec S))
    {x y : Diagram (printedDiagramSpec S)} (hx : x ∈ printedGenericDiagrams (printedDiagramSpec S))
    (hy : y ∈ printedGenericDiagrams (printedDiagramSpec S)) (r : Rank a) (n : ℕ) :
    renderedPrintedOutput S hc enum x r n = renderedPrintedOutput S hc enum y r n := by
  let D := printedDiagramSpec S
  induction r using (InvImage.wf (fun q : Rank a => q.1) wellFounded_lt).induction generalizing n with
  | h r ih =>
    rw [renderedPrintedOutput_unfold,renderedPrintedOutput_unfold]
    suffices hStep : ∀ shape : {sh : Shape r // D.shape r = sh},
        renderPrintedAtStep S hc enum x r (fun q => renderedPrintedOutput S hc enum x q.1) n shape =
          renderPrintedAtStep S hc enum y r (fun q => renderedPrintedOutput S hc enum y q.1) n shape
        from hStep _
    intro ⟨sh,hSh⟩
    cases sh with
    | base hZ =>
      exact congrArg (renderPrintedBottom enum) (printedWordBodyRoster_constant_on_generic
        D L hc (enum.read r) Unit hx hy n)
    | successor s hs parent =>
      let slot := (printedDiagramAddressData S).atlas.slot r n
      let hMark : printedAllowsMarker D r s.1 := by rw [printedAllowsMarker,hSh]
      have hBody := successorBodyRoster_constant_on_generic D L hc s.1 r
        (enum.read s.1) (enum.read r) hx hy slot
      cases parent with
      | none => exact congrArg (fun b => renderPrintedSuccessor enum hMark b [] []) hBody
      | some k =>
        have hPar := ih k.rank.1 k.rank.2 (k.parent n)
        exact congrArg₂ (fun b (q : PrintedRenderedOutput D k.rank.1) =>
          renderPrintedSuccessor enum hMark b q.label
            (q.word.map (fun p => printedNameLift D k.rank.1 p r k.rank.2.le))) hBody hPar
    | limit hl ladder code =>
      let P := NumberedWordBody (List ℕ)
      let Eval (b : P) (q : ∀ j : Fin b.1.length, PrintedRenderedOutput D (ladder j.1).1) :=
        renderPrintedLimit enum b (List.ofFn (fun j => (q j).label))
          (List.ofFn (fun j => (q j).word.map
            (fun e => printedNameLift D (ladder j.1).1 e r (ladder j.1).2.le)))
      let source (b : P) (j : Fin b.1.length) :=
        renderedPrintedOutput S hc enum x (ladder j.1).1 (renderedFinitePrefixNode b.1 j code)
      let target (b : P) (j : Fin b.1.length) :=
        renderedPrintedOutput S hc enum y (ladder j.1).1 (renderedFinitePrefixNode b.1 j code)
      change Eval (printedWordBodyRoster D L hc (enum.read r) (List ℕ) x n) (source _) =
        Eval (printedWordBodyRoster D L hc (enum.read r) (List ℕ) y n) (target _)
      rw [printedWordBodyRoster_constant_on_generic D L hc (enum.read r) (List ℕ) hx hy n]
      apply congrArg (Eval _)
      funext j
      exact ih (ladder j.1).1 (ladder j.1).2 (renderedFinitePrefixNode _ j code)

theorem renderedPrintedOutput_clopen_on_generic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (enum : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (n : ℕ)
    (b : PrintedRenderedOutput (printedDiagramSpec S) r) :
    IsClopen {x : printedGenericDiagrams (printedDiagramSpec S) |
      renderedPrintedOutput S hc enum x.1 r n = b} := by
  classical
  by_cases hh : ∃ x : printedGenericDiagrams (printedDiagramSpec S),
      renderedPrintedOutput S hc enum x.1 r n = b
  · obtain ⟨x,hx⟩ := hh
    have heq : {y : printedGenericDiagrams (printedDiagramSpec S) |
        renderedPrintedOutput S hc enum y.1 r n = b} = univ := by
      ext y
      exact ⟨fun _ => trivial,fun _ =>
        (renderedPrintedOutput_const_on_generic S hc enum y.2 x.2 r n).trans hx⟩
    rw [heq]
    exact isClopen_univ
  · have heq : {y : printedGenericDiagrams (printedDiagramSpec S) |
        renderedPrintedOutput S hc enum y.1 r n = b} = ∅ := by
      ext y
      exact ⟨fun h => hh ⟨y,h⟩,False.elim⟩
    rw [heq]
    exact isClopen_empty

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open scoped Classical
noncomputable section


end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order MeasureTheory
open scoped Classical
noncomputable section
/-- Locate a physical successor child under its already fixed parent.
Each parent has this same roster of bodies; the actual rendered label
and word will include that parent's data. -/
def printedSuccessorBodyPosition {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (s r : Rank a) (enS : ℕ → PrintedAlphabetName D s)
    (enR : ℕ → PrintedAlphabetName D r) (x : Diagram D) (body : NumberedSuccessorBody)
    (h : LegalNumberedSuccessorBody D L hc s r enS enR x body) : ℕ := by
  have hx : body ∈ range (successorBodyRoster D L hc s r enS enR x) :=
    (successorBodyRoster_bijective D L hc s r enS enR x).2.symm ▸ h
  exact Nat.find hx

theorem printedSuccessorBodyPosition_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    (x : Diagram D) (body : NumberedSuccessorBody)
    (h : LegalNumberedSuccessorBody D L hc s r enS enR x body) (n : ℕ) :
    printedSuccessorBodyPosition D L hc s r enS enR x body h = n ↔
      successorBodyRoster D L hc s r enS enR x n = body := by
  have he : successorBodyRoster D L hc s r enS enR x
      (printedSuccessorBodyPosition D L hc s r enS enR x body h) = body := by
    unfold printedSuccessorBodyPosition
    exact Nat.find_spec (show body ∈ range (successorBodyRoster D L hc s r enS enR x) from
      (successorBodyRoster_bijective D L hc s r enS enR x).2.symm ▸ h)
  exact ⟨fun hn => hn ▸ he,fun hy =>
    (successorBodyRoster_bijective D L hc s r enS enR x).1 (he.trans hy.symm)⟩


private theorem legalPrintedNoTripleBody {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (s r : Rank a) (enS : ℕ → PrintedAlphabetName D s)
    (enR : ℕ → PrintedAlphabetName D r) (hEnR : Surjective enR) (x : Diagram D)
    (p : ℕ × List (PrintedSemanticAlphabet D L hc x r)) :
    LegalNumberedSuccessorBody D L hc s r enS enR x
      (p.1,p.2.map (fun a => ((firstOccurrenceAlphabetEquiv D L hc enR hEnR x).symm a).1),[]) := by
  simp only [LegalNumberedSuccessorBody,numberedLowerNames,List.map_nil,List.nodup_nil,
    List.not_mem_nil,false_implies,implies_true,true_and,numberedUpperNames,List.flatMap_nil,List.append_nil]
  intro i hi
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hi
  exact ((firstOccurrenceAlphabetEquiv D L hc enR hEnR x).symm b).2

def printedSuccessorNoTripleIndex {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) (s r : Rank a) (enS : ℕ → PrintedAlphabetName D s)
    (enR : ℕ → PrintedAlphabetName D r) (hEnR : Surjective enR) (x : Diagram D) :
    (ℕ × List (PrintedSemanticAlphabet D L hc x r)) ↪ ℕ := by
  let first := (firstOccurrenceAlphabetEquiv D L hc enR hEnR x).symm
  let body (p : ℕ × List (PrintedSemanticAlphabet D L hc x r)) : NumberedSuccessorBody :=
    (p.1,p.2.map (fun a => (first a).1),[])
  have hBody (p : ℕ × List (PrintedSemanticAlphabet D L hc x r)) :
      LegalNumberedSuccessorBody D L hc s r enS enR x (body p) :=
    legalPrintedNoTripleBody D L hc s r enS enR hEnR x p
  let f (p : ℕ × List (PrintedSemanticAlphabet D L hc x r)) :=
    printedSuccessorBodyPosition D L hc s r enS enR x (body p) (hBody p)
  refine ⟨f,?_⟩
  intro p q he
  have hP := (printedSuccessorBodyPosition_read D L hc s r enS enR x (body p) (hBody p) (f p)).mp rfl
  have hQ := (printedSuccessorBodyPosition_read D L hc s r enS enR x (body q) (hBody q) (f q)).mp rfl
  have hB : body p = body q := hP.symm.trans (he.symm ▸ hQ)
  have hIndex : Injective (fun a => (first a).1) := fun _ _ h => first.injective (Subtype.ext h)
  exact Prod.ext (congrArg (fun b : NumberedSuccessorBody => b.1) hB)
    ((List.map_injective_iff.mpr hIndex) (congrArg (fun b : NumberedSuccessorBody => b.2.1) hB))

theorem printedSuccessorNoTripleIndex_actual {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) (s r : Rank a)
    (enS : ℕ → PrintedAlphabetName D s) (enR : ℕ → PrintedAlphabetName D r)
    (hEnR : Surjective enR) (x : Diagram D)
    (p : ℕ × List (PrintedSemanticAlphabet D L hc x r)) :
    successorBodyRoster D L hc s r enS enR x
      (printedSuccessorNoTripleIndex D L hc s r enS enR hEnR x p) =
      (p.1,p.2.map (fun a => ((firstOccurrenceAlphabetEquiv D L hc enR hEnR x).symm a).1),[]) :=
  (printedSuccessorBodyPosition_read D L hc s r enS enR x _
    (legalPrintedNoTripleBody D L hc s r enS enR hEnR x p) _).mp rfl

theorem actualAddressRung_has_successor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1) (n : ℕ) :
    ∃ s : Before (scheduleLadder L r hr n).1, ∃ hs : s.1.1+1 = (scheduleLadder L r hr n).1.1,
      scheduleShape S (scheduleLadder L r hr n).1 =
        .successor s hs (scheduleNode S (scheduleLadder L r hr n).1).parent := by
  have hPos := S.successors r hr n
  let t := (scheduleLadder L r hr n).1
  have h0 : t.1 ≠ 0 := by
    obtain ⟨s,hs⟩ := hPos
    change s+1 = t.1 at hs
    rw [← hs,← Order.succ_eq_add_one]
    exact ne_of_gt (zero_le.trans_lt (Order.lt_succ s))
  have hLim : ¬IsSuccLimit t.1 := by
    obtain ⟨s,hs⟩ := hPos
    change s+1 = t.1 at hs
    rw [← hs,← Order.succ_eq_add_one]
    exact Order.not_isSuccLimit_succ s
  change ∃ s : Before t, ∃ hs : s.1.1+1 = t.1,
    scheduleShape S t = .successor s hs (scheduleNode S t).parent
  rw [scheduleShape,dite_eq_right h0,dite_eq_right hLim]
  exact ⟨_,_,rfl⟩

def actualAddressRung_predecessor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1) (n : ℕ) :
    Before (scheduleLadder L r hr n).1 :=
  (actualAddressRung_has_successor S r hr n).choose


def printedFirstNameIndex {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (q : PrintedAlphabetName D r) : ℕ :=
  firstAlphabetOccurrence D L hc (E.read r) x (surjInv (E.onto r) q)

theorem printedFirstNameIndex_exact {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (q : PrintedAlphabetName D r) :
    printedFirstNameIndex D L hc E x q =
      ((firstOccurrenceAlphabetEquiv D L hc (E.read r) (E.onto r) x).symm
        (Quotient.mk (printedAlphabetSetoid D L hc x r) q)).1 := by
  let i := surjInv (E.onto r) q
  have hi : E.read r i = q := rightInverse_surjInv (E.onto r) q
  let k : {j // firstAlphabetOccurrence D L hc (E.read r) x j = j} :=
    ⟨firstAlphabetOccurrence D L hc (E.read r) x i,
      firstAlphabetOccurrence_idempotent D L hc (E.read r) x i⟩
  let e := firstOccurrenceAlphabetEquiv D L hc (E.read r) (E.onto r) x
  have he : e k = Quotient.mk (printedAlphabetSetoid D L hc x r) q :=
    Quotient.sound (hi ▸ firstAlphabetOccurrence_spec D L hc (E.read r) x i)
  exact congrArg Subtype.val (((e.symm_apply_apply k).symm).trans (congrArg e.symm he))

theorem printedFirstNameIndex_read {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (q : PrintedAlphabetName D r) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x => printedFirstNameIndex D L hc E x q) := by
  let i := surjInv (E.onto r) q
  refine ⟨fun j => (MeasurableSet.singleton j).preimage
    (firstAlphabetOccurrence_borel D L hc (E.read r) i), fun j => ?_⟩
  by_cases h : ∃ x : printedGenericDiagrams D, printedFirstNameIndex D L hc E x.1 q = j
  · obtain ⟨x,hx⟩ := h
    have he : {y : printedGenericDiagrams D | printedFirstNameIndex D L hc E y.1 q = j} = univ := by
      ext y
      simp only [mem_ofPred_eq,mem_univ,iff_true]
      change firstAlphabetOccurrence D L hc (E.read r) y.1 i = j
      exact (firstAlphabetOccurrence_constant_on_generic D L hc (E.read r) y.1 x.1 y.2 x.2 i).trans hx
    rw [he]
    exact isClopen_univ
  · rw [show {y : printedGenericDiagrams D | printedFirstNameIndex D L hc E y.1 q = j} = ∅ from
      eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x,hx⟩)]
    exact isClopen_empty


end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem CountableFieldRead.decidePred {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    (G : Set X) (P : X→Prop) (hb : MeasurableSet {x | P x})
    (hc : IsClopen {x : G | P x.1}) : CountableFieldRead G (fun x => decide (P x)) := by
  constructor
  · intro b
    cases b
    · simpa only [decide_eq_false_iff_not,compl_setOf] using hb.compl
    · simpa only [decide_eq_true_eq] using hb
  · intro b
    cases b
    · simpa only [decide_eq_false_iff_not,compl_setOf] using hc.compl
    · simpa only [decide_eq_true_eq] using hc

theorem printedSameNameBit_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    {r : Rank a} (p q : PrintedAlphabetName D r) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x => decide (AlphabetNameEq D x x p q)) := by
  refine CountableFieldRead.decidePred _ _
    ((printedNameComparison_borel D L hc p q).preimage (measurable_id.prodMk measurable_id)) ?_
  have ge : ∀ x : printedGenericDiagrams D, AlphabetNameEq D x.1 x.1 p q ↔ p=q :=
    fun x => alphabetNameEq_on_injective D L hc (printedGenericDiagrams_injective D a x.2) p q
  by_cases h : p=q
  · have e : {x : printedGenericDiagrams D | AlphabetNameEq D x.1 x.1 p q} = univ := by
      ext x
      exact ⟨fun _=>mem_univ x,fun _=>(ge x).mpr h⟩
    rw [e]
    exact isClopen_univ
  · have e : {x : printedGenericDiagrams D | AlphabetNameEq D x.1 x.1 p q} = ∅ := by
      ext x
      exact ⟨fun hd=>(h ((ge x).mp hd)).elim,fun hd=>hd.elim⟩
    rw [e]
    exact isClopen_empty

theorem printedNeighborBit_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (s : Rank a) (row : Diagram D→ℕ→Bool)
    (hRow : ∀ n, CountableFieldRead (printedGenericDiagrams D) (fun x=>row x n))
    (p : PrintedAlphabetName D s) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x => decide (printedNeighborMembership D x s (row x) p)) := by
  have hm : Measurable row := measurable_pi_iff.mpr (fun n=>measurable_to_countable' (hRow n).b)
  refine CountableFieldRead.decidePred _ _
    (printedNeighborMembership_borel D L hc s row hm p) ?_
  cases p with
  | actual _ n =>
    have e : {x : printedGenericDiagrams D | printedNeighborMembership D x.1 s (row x.1) (.actual s n)} =
        {x : printedGenericDiagrams D | row x.1 n=true} := Set.ext
      (fun x=>printedNeighborMembership_on_generic D L hc x.2 s (row x.1) n)
    rw [e]
    exact (hRow n).c true
  | dummy => exact isClopen_empty
  | marker => exact isClopen_empty

theorem printedParentIndicator_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    {s : Rank a} (q : Option (PrintedAlphabetName D s)) (p : PrintedAlphabetName D s) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x=>decide (alphabetParentIndicator D x q p)) := by
  cases q with
  | none =>
    have e : (fun x : Diagram D => decide (alphabetParentIndicator D x none p)) = fun _=>false := by
      funext x
      simp [alphabetParentIndicator]
    rw [e]
    exact CountableFieldRead.const _ false
  | some q =>
    have e : (fun x : Diagram D => decide (alphabetParentIndicator D x (some q) p)) =
        (fun x=>decide (AlphabetNameEq D x x p q)) := by
      funext x
      simp [alphabetParentIndicator]
    rw [e]
    exact printedSameNameBit_read D L hc p q

theorem printedShapeCast_measurable {a : Ordinal.{u}} {r : Rank a} {c c' : Shape r} (h : c=c') :
    Measurable (fun y : c.Entry => Eq.mp (congrArg Shape.Entry h) y) := by
  subst c'
  exact measurable_id

theorem printedShapeCast_continuous {a : Ordinal.{u}} {r : Rank a} {c c' : Shape r} (h : c=c') :
    Continuous (fun y : c.Entry => Eq.mp (congrArg Shape.Entry h) y) := by
  subst c'
  exact continuous_id

theorem printedActualSuccessorRho_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (i : ℕ) (p : PrintedAlphabetName D s) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x => printedSuccessorRho D x s
        (Eq.mp (congrArg Shape.Entry h) (x r i)) (printedSuccessorParentName D r s hs pa i) p) := by
  let R (x : Diagram D) : ℕ→Bool := Eq.mp (congrArg Shape.Entry h) (x r i)
  have hR (n : ℕ) : CountableFieldRead (printedGenericDiagrams D) (fun x=>R x n) := by
    have hm : Measurable (fun x : Diagram D=>R x n) := by
      have hc := printedShapeCast_measurable h
      exact (measurable_pi_apply n).comp (hc.comp ((measurable_pi_apply i).comp (measurable_pi_apply r)))
    have hC : Continuous (fun x : Diagram D=>R x n) := by
      have hc := printedShapeCast_continuous h
      exact (continuous_apply n).comp (hc.comp ((continuous_apply i).comp (continuous_apply r)))
    exact ⟨fun b => hm (measurableSet_singleton b),fun b => (isClopen_discrete {b}).preimage
      (hC.comp continuous_subtype_val)⟩
  let Q := printedSuccessorParentName D r s hs pa i
  have hh := (printedNeighborBit_read D L hc s R hR p).pair
    (printedParentIndicator_read D L hc Q p)
  let convertBit := fun t : Bool × Bool => 2*(if t.1 then 1 else 0)+(if t.2 then 1 else 0)
  have hh₀ := hh.map convertBit
  have e : (fun x => printedSuccessorRho D x s (R x) Q p) = convertBit ∘
      (fun x => (decide (printedNeighborMembership D x s (R x) p),
        decide (alphabetParentIndicator D x Q p))) := by
    funext x
    unfold printedSuccessorRho convertBit
    by_cases h₀ : printedNeighborMembership D x s (R x) p <;>
      by_cases h₁ : alphabetParentIndicator D x Q p <;> simp [h₀,h₁]
  rw [e]
  exact hh₀

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedActualSuccessorRho_read

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def PrintedAlphabetName.successorTag {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a} :
    PrintedAlphabetName D r→ℕ
  | .dummy _ => 0
  | .marker .. => 1
  | .actual .. => 2

theorem printedMarkerFromSuccessor_predecessor {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) {q : Rank a} (hq : printedAllowsMarker D r q) : q=s := by
  unfold printedAllowsMarker at hq
  rw [h] at hq
  exact hq

/-- The actual finite-word test at a successor letter reads the
semantic member bit and inherited parent bit on arbitrary raw codes.
A marker tests just its named letter; the dummy reads zero. -/
def printedSuccessorLetterValue {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (x : Diagram D) (e : PrintedAlphabetName D r) (p : PrintedAlphabetName D s) : ℕ :=
  match e with
  | .dummy _ => 0
  | .actual _ i => printedSuccessorRho D x s (Eq.mp (congrArg Shape.Entry h) (x r i))
      (printedSuccessorParentName D r s hs pa i) p
  | .marker hq q =>
    if AlphabetNameEq D x x p (Eq.mp (congrArg (PrintedAlphabetName D)
      (printedMarkerFromSuccessor_predecessor D r s hs hlt pa h hq)) q) then 1 else 0

theorem printedSuccessorLetterValue_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (e : PrintedAlphabetName D r) (p : PrintedAlphabetName D s) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x=>printedSuccessorLetterValue D r s hs hlt pa h x e p) := by
  cases e with
  | dummy => exact CountableFieldRead.const _ 0
  | actual _ i => exact printedActualSuccessorRho_read D L hc r s hs hlt pa h i p
  | marker hq q =>
    let v := Eq.mp (congrArg (PrintedAlphabetName D)
      (printedMarkerFromSuccessor_predecessor D r s hs hlt pa h hq)) q
    have hra := (printedSameNameBit_read D L hc p v).map (fun b => if b then (1 : ℕ) else 0)
    have e : (fun x => printedSuccessorLetterValue D r s hs hlt pa h x (.marker hq q) p) =
        (fun b => if b then (1 : ℕ) else 0) ∘ (fun x => decide (AlphabetNameEq D x x p v)) := by
      funext x
      by_cases h' : AlphabetNameEq D x x p v <;> simp [printedSuccessorLetterValue,v] at h' ⊢ <;> simp_all
    rw [e]
    exact hra

def printedSuccessorWordProfile {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (x : Diagram D) (word : List (PrintedAlphabetName D r)) (tests : List (PrintedAlphabetName D s)) :
    List (ℕ × List ℕ) :=
  word.map (fun e => (e.successorTag,tests.map (printedSuccessorLetterValue D r s hs hlt pa h x e)))

theorem printedSuccessorWordProfile_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (word : List (PrintedAlphabetName D r)) (tests : List (PrintedAlphabetName D s)) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x => printedSuccessorWordProfile D r s hs hlt pa h x word tests) := by
  unfold printedSuccessorWordProfile
  exact CountableFieldRead.listMap
    (fun e : PrintedAlphabetName D r => (CountableFieldRead.const (printedGenericDiagrams D) e.successorTag).pair
      (CountableFieldRead.listMap (printedSuccessorLetterValue_read D L hc r s hs hlt pa h e) tests))
    word

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorWordProfile_read

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

abbrev PrintedLiteralSuccessorFields {a : Ordinal.{u}} (D : DiagramSpec a) (r s : Rank a) :=
  ℕ × List ℕ × List (PrintedAlphabetName D r) × List (PrintedAlphabetName D r) ×
    List (PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r))

abbrev PrintedLetterVector := List (ℕ × List ℕ)

abbrev PrintedRestrictionCode :=
  ℕ × List ℕ × PrintedLetterVector × PrintedLetterVector × List (List ℕ × ℕ × PrintedLetterVector)

def printedSemanticKeyPositions {a : Ordinal.{u}} (D : DiagramSpec a)
    {s : Rank a} (x : Diagram D) (key : PrintedAlphabetName D s)
    (tests : List (PrintedAlphabetName D s)) : List ℕ :=
  ((tests.zipIdx).filter (fun q => decide (AlphabetNameEq D x x key q.1))).map Prod.snd

theorem printedSemanticKeyPositions_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {s : Rank a} (key : PrintedAlphabetName D s)
    (tests : List (PrintedAlphabetName D s)) :
    CountableFieldRead (printedGenericDiagrams D) (fun x => printedSemanticKeyPositions D x key tests) := by
  let rd (q : PrintedAlphabetName D s × ℕ) (x : Diagram D) :=
    (decide (AlphabetNameEq D x x key q.1),q.2)
  have hrd (q : PrintedAlphabetName D s × ℕ) :
      CountableFieldRead (printedGenericDiagrams D) (rd q) :=
    (printedSameNameBit_read D L hc key q.1).pair (CountableFieldRead.const _ q.2)
  let keep (q : List (Bool × ℕ)) := (q.filter Prod.fst).map Prod.snd
  have h := (CountableFieldRead.listMap hrd tests.zipIdx).map keep
  have eqn (l : List (PrintedAlphabetName D s × ℕ)) (x : Diagram D) :
      keep (l.map (fun q => rd q x)) =
        (l.filter (fun q => decide (AlphabetNameEq D x x key q.1))).map Prod.snd := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      by_cases h : AlphabetNameEq D x x key q.1 <;>
        simp [keep,rd,h,List.filter_map] at ih ⊢ <;> exact ih
  have he : keep ∘ (fun x => tests.zipIdx.map (fun q => rd q x)) =
      (fun x => printedSemanticKeyPositions D x key tests) := funext (eqn tests.zipIdx)
  rwa [he] at h

/-- The complete printed restriction b|U. Only triples whose keys
appear in U are retained; their addresses are the complete position
list in U, not a first-occurrence key code. Parent and main words
stay separate, as do the label and retained triple words. -/
def printedLiteralRestriction {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (x : Diagram D) (b : PrintedLiteralSuccessorFields D r s) (U : List (PrintedAlphabetName D s)) :
    PrintedRestrictionCode :=
  let wp := fun word => printedSuccessorWordProfile D r s hs hlt pa h x word U
  ⟨b.1,b.2.1,wp b.2.2.1,wp b.2.2.2.1,
    (b.2.2.2.2.map (fun t => (printedSemanticKeyPositions D x t.1 U,t.2.1,wp t.2.2))).filter
      (fun t => !t.1.isEmpty)⟩

theorem printedLiteralRestriction_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (b : PrintedLiteralSuccessorFields D r s) (U : List (PrintedAlphabetName D s)) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x => printedLiteralRestriction D r s hs hlt pa h x b U) := by
  let wp := fun (word : List (PrintedAlphabetName D r)) (x : Diagram D) =>
    printedSuccessorWordProfile D r s hs hlt pa h x word U
  have T := fun t : PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r) =>
    (printedSemanticKeyPositions_read D L hc t.1 U).pair
      ((CountableFieldRead.const (printedGenericDiagrams D) t.2.1).pair
       (printedSuccessorWordProfile_read D L hc r s hs hlt pa h t.2.2 U))
  have H := (CountableFieldRead.const (printedGenericDiagrams D) b.1).pair
    ((CountableFieldRead.const (printedGenericDiagrams D) b.2.1).pair
      ((printedSuccessorWordProfile_read D L hc r s hs hlt pa h b.2.2.1 U).pair
        ((printedSuccessorWordProfile_read D L hc r s hs hlt pa h b.2.2.2.1 U).pair
          ((CountableFieldRead.listMap T b.2.2.2.2).map
            (fun t => t.filter (fun t => !t.1.isEmpty))))))
  exact H

theorem printedLiteralRestriction_variable_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa)
    (b : Diagram D→PrintedLiteralSuccessorFields D r s) (U : Diagram D→List (PrintedAlphabetName D s))
    (hb : CountableFieldRead (printedGenericDiagrams D) b)
    (hU : CountableFieldRead (printedGenericDiagrams D) U) :
    CountableFieldRead (printedGenericDiagrams D)
      (fun x => printedLiteralRestriction D r s hs hlt pa h x (b x) (U x)) := by
  have : Countable (Rank a) := hc
  exact (hb.pair hU).bind (fun p => printedLiteralRestriction_read D L hc r s hs hlt pa h p.1 p.2)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLiteralRestriction_variable_read

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedLiteralSuccessorFields_at {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (p : Option (ParentSpec r)) (x : Diagram (printedDiagramSpec S)) (i : ℕ) :
    PrintedLiteralSuccessorFields (printedDiagramSpec S) r s :=
  let D := printedDiagramSpec S
  let b := successorBodyRoster D L hc s r (E.read s) (E.read r) x ((printedDiagramAddressData S).atlas.slot r i)
  let parent : List ℕ × List (PrintedAlphabetName D r) :=
    match p with
    | none => ([],[])
    | some q =>
      let v := renderedPrintedOutput S hc E x q.rank.1 (q.parent i)
      (v.label,v.word.map (fun e=>printedNameLift D q.rank.1 e r q.rank.2.le))
  ⟨b.1,parent.1,parent.2,b.2.1.map (E.read r),
    b.2.2.map (fun t => (E.read s t.1,t.2.1,t.2.2.map (E.read r)))⟩

theorem renderedPrintedOutput_readField {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (i : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x => renderedPrintedOutput S hc E x r i) :=
  CountableFieldRead.of_fixed_on _ (renderedPrintedOutput_borel_fibres S hc E r i)
    (fun x y => renderedPrintedOutput_const_on_generic S hc E x.2 y.2 r i)

theorem printedLiteralSuccessorFields_at_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (p : Option (ParentSpec r)) (i : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x => printedLiteralSuccessorFields_at S hc E r s p x i) := by
  have : Countable (Rank a) := hc
  let D := printedDiagramSpec S
  let slot := (printedDiagramAddressData S).atlas.slot r i
  let B := fun x => successorBodyRoster D L hc s r (E.read s) (E.read r) x slot
  have hB : CountableFieldRead (printedGenericDiagrams D) B :=
    CountableFieldRead.of_fixed_on _
      (successorBodyRoster_borel_fibres D L hc s r (E.read s) (E.read r) slot)
      (fun x y => successorBodyRoster_constant_on_generic D L hc s r (E.read s) (E.read r) x.2 y.2 slot)
  let mk (b : NumberedSuccessorBody) (q : List ℕ × List (PrintedAlphabetName D r)) :
      PrintedLiteralSuccessorFields D r s :=
    (b.1,q.1,q.2,b.2.1.map (E.read r),b.2.2.map (fun t => (E.read s t.1,t.2.1,t.2.2.map (E.read r))))
  cases p with
  | none =>
    exact hB.map (fun b => mk b ([],[]))
  | some p =>
    let f (v : PrintedRenderedOutput D p.rank.1) :=
      (v.label,v.word.map (fun e=>printedNameLift D p.rank.1 e r p.rank.2.le))
    exact (hB.pair ((renderedPrintedOutput_readField S hc E p.rank.1 (p.parent i)).map f)).map
      (fun z => mk z.1 z.2)

/-- The full successor bit lookup of the master corpus, on the
actual recursively enumerated raw rosters at both ranks. This
is the literal printed T(r,L(u),b|U(u)); the table itself is
fixed across all inputs and all independent parameters. -/
def printedCorpusSuccessorBit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (i j : ℕ) : Bool :=
  let u := renderedPrintedOutput S hc E x s j
  T r u.label (printedLiteralRestriction (printedDiagramSpec S) r s hs hlt p h x
    (printedLiteralSuccessorFields_at S hc E r s p x i) u.word)

theorem printedCorpusSuccessorBit_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (i j : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x => printedCorpusSuccessorBit S hc E T r s hs hlt p h x i j) := by
  have : Countable (Rank a) := hc
  let D := printedDiagramSpec S
  have hU := renderedPrintedOutput_readField S hc E s j
  have hB := printedLiteralSuccessorFields_at_read S hc E r s p i
  exact (hU.pair hB).bind (fun ub =>
    (printedLiteralRestriction_read D L hc r s hs hlt p h ub.2 ub.1.word).map (T r ub.1.label))

theorem printedCorpusSuccessorRow_measurable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p) (i : ℕ) :
    Measurable (fun x j => printedCorpusSuccessorBit S hc E T r s hs hlt p h x i j) :=
  measurable_pi_iff.mpr (fun j => measurable_to_countable' (printedCorpusSuccessorBit_read
    S hc E T r s hs hlt p h i j).b)

theorem printedCorpusSuccessorRow_continuous_generic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p) (i : ℕ) :
    ContinuousOn (fun x j => printedCorpusSuccessorBit S hc E T r s hs hlt p h x i j)
      (printedGenericDiagrams (printedDiagramSpec S)) :=
  continuousOn_iff_continuous_domRestrict.mpr (continuous_pi fun j =>
    continuous_discrete_rng.mpr (fun b =>
      (printedCorpusSuccessorBit_read S hc E T r s hs hlt p h i j).c b |>.2))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedCorpusSuccessorRow_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.printedCorpusSuccessorRow_continuous_generic

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

abbrev PrintedCantor := ℕ→Bool

/-- Tag the dummy and every actual bottom real into disjoint
clopen halves. There are no markers at rank zero. -/
def printedBottomNameReal {a : Ordinal.{u}} (D : DiagramSpec a) (r : Rank a)
    (hr : r.1=0) (h : D.shape r=.base hr) (x : Diagram D)
    (e : PrintedAlphabetName D r) : PrintedCantor :=
  match e with
  | .dummy _ => fun _=>false
  | .actual _ i => fun
    | 0 => true
    | n+1 => (Eq.mp (congrArg Shape.Entry h) (x r i) : PrintedCantor) n
  | .marker m _ => False.elim (by simp [printedAllowsMarker,h] at m)

theorem printedBottomNameReal_continuous {a : Ordinal.{u}} (D : DiagramSpec a) (r : Rank a)
    (hr : r.1=0) (h : D.shape r=.base hr) (e : PrintedAlphabetName D r) :
    Continuous (fun x => printedBottomNameReal D r hr h x e) := by
  cases e with
  | dummy => exact continuous_const
  | actual _ i =>
    refine continuous_pi fun n => ?_
    cases n with
    | zero => exact continuous_const
    | succ n =>
      exact (continuous_apply n).comp ((printedShapeCast_continuous h).comp
        ((continuous_apply i).comp (continuous_apply r)))
  | marker m _ => exact False.elim (by simp [printedAllowsMarker,h] at m)

theorem printedBottomNameReal_measurable {a : Ordinal.{u}} (D : DiagramSpec a) (r : Rank a)
    (hr : r.1=0) (h : D.shape r=.base hr) (e : PrintedAlphabetName D r) :
    Measurable (fun x => printedBottomNameReal D r hr h x e) := by
  cases e with
  | dummy => exact measurable_const
  | actual _ i =>
    refine measurable_pi_iff.mpr (fun n=>?_ )
    cases n with
    | zero => exact measurable_const
    | succ n =>
      exact (measurable_pi_apply n).comp ((printedShapeCast_measurable h).comp
        ((measurable_pi_apply i).comp (measurable_pi_apply r)))
  | marker m _ => exact False.elim (by simp [printedAllowsMarker,h] at m)

structure PrintedBottomWordCode where
  encode : ∀ (m n : ℕ), (Fin n→PrintedCantor) → PrintedCantor
  continuous_slice : ∀ m n, Continuous (encode m n)
  disjoint_slices : ∀ m n j k, (m,n)≠(j,k) → Disjoint (range (encode m n)) (range (encode j k))
  each_injective : ∀ m n, Injective (encode m n)

def printedBottomBodyReal {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr)
    (x : Diagram (printedDiagramSpec S)) (b : NumberedWordBody Unit) : PrintedCantor :=
  Q.encode b.2.1 b.2.2.length
    (fun j => printedBottomNameReal (printedDiagramSpec S) r hr h x (E.read r (b.2.2.get j)))

theorem printedBottomBodyReal_continuous {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr) (b : NumberedWordBody Unit) :
    Continuous (fun x => printedBottomBodyReal S E Q r hr h x b) :=
  (Q.continuous_slice _ _).comp (continuous_pi fun j =>
    printedBottomNameReal_continuous _ r hr h (E.read r (b.2.2.get j)))

theorem printedBottomBodyReal_measurable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr) (b : NumberedWordBody Unit) :
    Measurable (fun x => printedBottomBodyReal S E Q r hr h x b) :=
  (Q.continuous_slice _ _).measurable.comp (measurable_pi_iff.mpr (fun j =>
    printedBottomNameReal_measurable _ r hr h (E.read r (b.2.2.get j))))

def printedCorpusBottom {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) : PrintedCantor :=
  printedBottomBodyReal S E Q r hr h x (printedWordBodyRoster (printedDiagramSpec S) L hc
    (E.read r) Unit x i)

theorem printedCorpusBottom_measurable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr) (i : ℕ) :
    Measurable (fun x => printedCorpusBottom S hc E Q r hr h x i) := by
  let D := printedDiagramSpec S
  let B := fun x => printedWordBodyRoster D L hc (E.read r) Unit x i
  letI : MeasurableSpace (NumberedWordBody Unit) := ⊤
  haveI : MeasurableSingletonClass (NumberedWordBody Unit) := ⟨fun _=>trivial⟩
  have hB : Measurable B := measurable_to_countable'
    (printedWordBodyRoster_borel_fibres D L hc (E.read r) Unit i)
  let f := fun y : Diagram D × NumberedWordBody Unit => printedBottomBodyReal S E Q r hr h y.1 y.2
  have hf : Measurable f := measurable_from_prod_countable_left (f:=f)
    (fun b=>printedBottomBodyReal_measurable S E Q r hr h b)
  exact hf.comp (measurable_id.prodMk hB)

theorem printedCorpusBottom_continuous_generic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr) (i : ℕ) :
    ContinuousOn (fun x => printedCorpusBottom S hc E Q r hr h x i)
      (printedGenericDiagrams (printedDiagramSpec S)) := by
  let D := printedDiagramSpec S
  let G := printedGenericDiagrams D
  by_cases he : G.Nonempty
  · obtain ⟨a,ha⟩ := he
    let b := printedWordBodyRoster D L hc (E.read r) Unit a i
    refine (printedBottomBodyReal_continuous S E Q r hr h b).continuousOn.congr (fun x hx => ?_)
    unfold printedCorpusBottom
    rw [printedWordBodyRoster_constant_on_generic D L hc (E.read r) Unit hx ha i]
  · have hz : G=∅ := not_nonempty_iff_eq_empty.mp he
    rw [show printedGenericDiagrams (printedDiagramSpec S)=∅ from hz]
    exact continuousOn_empty _

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedCorpusBottom_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.printedCorpusBottom_continuous_generic

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedWordPacket (n : ℕ) (x : Fin n→PrintedCantor) (k : ℕ) : Bool :=
  let z := Nat.unpair k
  if h : z.1<n then x ⟨z.1,h⟩ z.2 else false

theorem printedWordPacket_injective (n : ℕ) : Injective (printedWordPacket n) := by
  intro x y h
  funext i j
  have e := congrFun h (Nat.pair i.1 j)
  simpa [printedWordPacket,Nat.unpair_pair,i.2] using e

theorem printedWordPacket_continuous (n : ℕ) : Continuous (printedWordPacket n) := by
  refine continuous_pi (fun k => ?_)
  unfold printedWordPacket
  by_cases h : (Nat.unpair k).1<n
  · simp only [dite_eq_left h]
    exact (continuous_apply (Nat.unpair k).2).comp (continuous_apply (⟨(Nat.unpair k).1,h⟩ : Fin n))
  · simp only [dite_eq_right h]
    exact continuous_const

def printedLengthTag (n : ℕ) (x : PrintedCantor) (k : ℕ) : Bool :=
  if k<n then true else if k=n then false else x (k-(n+1))

theorem printedLengthTag_readsLen {n m : ℕ} {x y : PrintedCantor}
    (h : printedLengthTag n x = printedLengthTag m y) : n=m := by
  rcases lt_trichotomy n m with hn|he|hm
  · have e := congrFun h n
    simp [printedLengthTag,hn,ne_of_lt hn] at e
  · exact he
  · have e := congrFun h m
    simp [printedLengthTag,hm,ne_of_gt hm] at e

theorem printedLengthTag_injective (n : ℕ) : Injective (printedLengthTag n) := by
  intro x y h
  funext k
  have e := congrFun h (n+1+k)
  have hlt : n<n+1+k := by omega
  have he : n+1+k-(n+1)=k := by omega
  simpa only [printedLengthTag,not_lt_of_ge hlt.le,ne_of_gt hlt,ite_false,he] using e

theorem printedLengthTag_continuous (n : ℕ) : Continuous (printedLengthTag n) := by
  refine continuous_pi (fun k => ?_)
  unfold printedLengthTag
  by_cases h : k<n
  · simp only [if_pos h]; exact continuous_const
  · simp only [if_neg h]
    by_cases h' : k=n
    · simp only [if_pos h']; exact continuous_const
    · simp only [if_neg h']; exact continuous_apply _

/-- Restrict the already constructed common finite-test word bank to
finite words. Its injection on the single m-labelled Cantor packet
gives all disjoint lengths without using a separate Baire bank. -/
def printedBottomCodeFromBank (p : ℕ→PrintedCantor→PrintedCantor)
    (hp : Injective (fun z : ℕ×PrintedCantor => p z.1 z.2))
    (hC : ∀ m, Continuous (p m)) : PrintedBottomWordCode where
  encode m n x := p m (printedLengthTag n (printedWordPacket n x))
  continuous_slice m n := (hC m).comp
    ((printedLengthTag_continuous n).comp (printedWordPacket_continuous n))
  disjoint_slices := by
    intro m n j k h
    refine Set.disjoint_left.mpr (fun z hz hZ => ?_)
    obtain ⟨x,hx⟩ := hz
    obtain ⟨y,hy⟩ := hZ
    have eq := @hp (m,printedLengthTag n (printedWordPacket n x))
      (j,printedLengthTag k (printedWordPacket k y)) (hx.trans hy.symm)
    exact h (Prod.ext (congrArg (fun q : ℕ × PrintedCantor => q.1) eq) (printedLengthTag_readsLen (congrArg (fun q : ℕ × PrintedCantor => q.2) eq)))
  each_injective m n := by
    intro x y h
    have eq := @hp (m,printedLengthTag n (printedWordPacket n x))
      (m,printedLengthTag n (printedWordPacket n y)) h
    exact printedWordPacket_injective n (printedLengthTag_injective n (congrArg Prod.snd eq))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedBottomCodeFromBank

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedMasterCorpusEntry {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (R : ∀ r : Rank a, IsSuccLimit r.1 → Diagram (printedDiagramSpec S) → ℕ → ℕ → ℕ)
    (r : Rank a) (c : Shape r) (h : (printedDiagramSpec S).shape r=c)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) : c.Entry :=
  match c with
  | .base hr => printedCorpusBottom S hc E Q r hr h x i
  | .successor q hr pa => fun j => printedCorpusSuccessorBit S hc E T r q.1 hr q.2 pa h x i j
  | .limit hr _ _ => R r hr x i

/-- One raw product map assembled by the actual schedule shape, with
no genericity requirement on the raw input. -/
def printedMasterCorpus {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (R : ∀ r : Rank a, IsSuccLimit r.1 → Diagram (printedDiagramSpec S) → ℕ → ℕ → ℕ) :
    Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S) :=
  fun x r i => printedMasterCorpusEntry S hc E Q T R r ((printedDiagramSpec S).shape r) rfl x i

theorem printedMasterCorpus_measurable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (R : ∀ r : Rank a, IsSuccLimit r.1 → Diagram (printedDiagramSpec S) → ℕ → ℕ → ℕ)
    (hR : ∀ r hr i, Measurable (fun x => R r hr x i)) :
    Measurable (printedMasterCorpus S hc E Q T R) := by
  refine measurable_pi_iff.mpr (fun r=>measurable_pi_iff.mpr (fun i=>?_))
  have hM (c : Shape r) (h : (printedDiagramSpec S).shape r=c) :
      Measurable (fun x => printedMasterCorpusEntry S hc E Q T R r c h x i) := by
    cases c with
    | base hr => exact printedCorpusBottom_measurable S hc E Q r hr h i
    | successor q hr pa =>
      exact printedCorpusSuccessorRow_measurable S hc E T r q.1 hr q.2 pa h i
    | limit hr _ _ => exact hR r hr i
  exact hM _ rfl

theorem printedMasterCorpus_continuous_generic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (R : ∀ r : Rank a, IsSuccLimit r.1 → Diagram (printedDiagramSpec S) → ℕ → ℕ → ℕ)
    (hR : ∀ r hr i, Continuous (fun x : printedGenericDiagrams (printedDiagramSpec S) => R r hr x.1 i)) :
    ContinuousOn (printedMasterCorpus S hc E Q T R) (printedGenericDiagrams (printedDiagramSpec S)) := by
  refine continuousOn_iff_continuous_domRestrict.mpr (continuous_pi fun r=>continuous_pi fun i=>?_)
  have hC (c : Shape r) (h : (printedDiagramSpec S).shape r=c) :
      Continuous (fun x : printedGenericDiagrams (printedDiagramSpec S) =>
        printedMasterCorpusEntry S hc E Q T R r c h x.1 i) := by
    cases c with
    | base hr =>
      exact continuousOn_iff_continuous_domRestrict.mp
        (printedCorpusBottom_continuous_generic S hc E Q r hr h i)
    | successor q hr pa =>
      exact continuousOn_iff_continuous_domRestrict.mp
        (printedCorpusSuccessorRow_continuous_generic S hc E T r q.1 hr q.2 pa h i)
    | limit hr _ _ => exact hR r hr i
  exact hC _ rfl

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedMasterCorpus_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.printedMasterCorpus_continuous_generic

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

theorem printedRungDominates {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Rank a)) (r : Rank a) (hr : IsSuccLimit r.1) (u : Before r) :
    ∃ n, u.1.1≤(scheduleLadder L r hr n).1.1 := by
  let f : Iio r.1→Iio a := fun q=>⟨q.1,(show q.1<r.1 from q.2).trans r.2⟩
  have : Countable (Iio r.1) := Function.Injective.countable
    (f:=f) (fun x y h=>Subtype.ext (congrArg (fun t : Iio a => t.1) h))
  exact L.cofinal r.1 hr inferInstance u.1.1 u.2

def printedFirstDominatingRung {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Rank a)) (r : Rank a) (hr : IsSuccLimit r.1) (u : Before r) : ℕ :=
  Nat.find (printedRungDominates (L:=L) hc r hr u)

theorem printedFirstDominatingRung_spec {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (hc : Countable (Rank a)) (r : Rank a) (hr : IsSuccLimit r.1) (u : Before r) :
    u.1.1≤(scheduleLadder L r hr (printedFirstDominatingRung (L:=L) hc r hr u)).1.1 :=
  Nat.find_spec (printedRungDominates (L:=L) hc r hr u)

def printedActualLimitPrefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1) (i n : ℕ)
    (x : Diagram (printedDiagramSpec S)) : ℕ :=
  prefixRead n (S.words r n) (Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr)) (x r i))

theorem printedActualLimitPrefix_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1) (i n : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S)) (printedActualLimitPrefix S r hr i n) := by
  have hm : Measurable (printedActualLimitPrefix S r hr i n) :=
    (prefixRead_measurable n (S.words r n)).comp
      ((printedShapeCast_measurable (scheduleShape_limit S r hr)).comp
        ((measurable_pi_apply i).comp (measurable_pi_apply r)))
  have hp : Continuous (prefixRead n (S.words r n)) :=
    (continuous_of_discreteTopology (f:=S.words r n)).comp
      (continuous_pi fun j : Fin (n+1) => continuous_apply j.1)
  have hi : Continuous (fun x : Diagram (printedDiagramSpec S) => x r i) :=
    (continuous_apply i).comp (continuous_apply r)
  have hc : Continuous (printedActualLimitPrefix S r hr i n) :=
    hp.comp ((printedShapeCast_continuous (scheduleShape_limit S r hr)).comp hi)
  exact ⟨fun n=>hm (measurableSet_singleton n),fun n=>(isClopen_discrete {n}).preimage
    (hc.comp continuous_subtype_val)⟩

def printedDirectLimitCoordinate {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (r : Rank a) (hr : IsSuccLimit r.1) (n : ℕ)
    (e : PrintedAlphabetName (printedDiagramSpec S) r)
    (x : Diagram (printedDiagramSpec S)) :
    PrintedAlphabetName (printedDiagramSpec S) (scheduleLadder L r hr n).1 :=
  match e with
  | .dummy _ => .dummy _
  | .actual _ i => .actual _ (printedActualLimitPrefix S r hr i n x)
  | @PrintedAlphabetName.marker _ _ _ t ht p =>
    let q : Before r := ⟨t,printedAllowsMarker_lt _ ht⟩
    if hn : n=printedFirstDominatingRung (L:=L) hc r hr q then
      printedNameLift _ t p (scheduleLadder L r hr n).1 (hn.symm ▸
        printedFirstDominatingRung_spec (L:=L) hc r hr q)
    else .dummy _

theorem printedDirectLimitCoordinate_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (r : Rank a) (hr : IsSuccLimit r.1)
    (n : ℕ) (e : PrintedAlphabetName (printedDiagramSpec S) r) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (printedDirectLimitCoordinate S hc r hr n e) := by
  have : Countable (Rank a) := hc
  cases e with
  | dummy => exact CountableFieldRead.const _ _
  | actual _ i =>
    exact (printedActualLimitPrefix_read S r hr i n).map (PrintedAlphabetName.actual _)
  | marker ht p =>
    exact CountableFieldRead.const _ _

def printedStableLimitTag {a : Ordinal.{u}} {D : DiagramSpec a}
    (tag : Rank a↪ℕ) {r : Rank a} : PrintedAlphabetName D r→ℕ
  | .dummy _ => 0
  | .actual .. => 1
  | @PrintedAlphabetName.marker _ _ _ s _ _ => tag s+2

def printedDirectStartNumber (len m n : ℕ) (tags : List ℕ) : ℕ :=
  if n=len then Nat.pair m (Encodable.encode tags)+1 else 0

theorem printedDirectStartNumber_nonzero_iff (len m n : ℕ) (tags : List ℕ) :
    printedDirectStartNumber len m n tags ≠ 0 ↔ n=len := by
  by_cases h : n=len <;> simp [printedDirectStartNumber,h]

theorem printedDirectStartNumber_start_inject (n m k : ℕ) (xs ys : List ℕ)
    (h : printedDirectStartNumber n m n xs = printedDirectStartNumber n k n ys) :
    m=k ∧ xs=ys := by
  have e : Nat.pair m (Encodable.encode xs)=Nat.pair k (Encodable.encode ys) := by
    simpa [printedDirectStartNumber] using h
  have eq := congrArg Nat.unpair e
  simp only [Nat.unpair_pair,Prod.mk.injEq] at eq
  exact ⟨eq.1,Encodable.encode_injective eq.2⟩

theorem printedRungRank_le {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (r : Rank a) (hr : IsSuccLimit r.1) {i n : ℕ} (h : i≤n) :
    (scheduleLadder L r hr i).1.1≤(scheduleLadder L r hr n).1.1 :=
  (L.increasing r.1 hr).monotone h

def printedDirectLimitWordNumbers {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (w : List ℕ) (n : ℕ) (x : Diagram (printedDiagramSpec S)) : List ℕ :=
  w.flatMap (fun v => List.ofFn (fun j : Fin (n+1) =>
    let t := (scheduleLadder L r hr n).1
    let s := (scheduleLadder L r hr j.1).1
    let d := printedDirectLimitCoordinate S hc r hr j.1 (E.read r v) x
    printedFirstNameIndex (printedDiagramSpec S) L hc E x
      (printedNameLift _ s d t (printedRungRank_le (L:=L) r hr (Nat.le_of_lt_succ j.2)))))

theorem printedDirectLimitWordNumbers_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (w : List ℕ) (n : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (printedDirectLimitWordNumbers S hc E r hr w n) := by
  have : Countable (Rank a) := hc
  let G := printedGenericDiagrams (printedDiagramSpec S)
  let t := (scheduleLadder L r hr n).1
  have H (v : ℕ) (j : Fin (n+1)) :
      CountableFieldRead G (fun x =>
        printedFirstNameIndex (printedDiagramSpec S) L hc E x
          (printedNameLift _ (scheduleLadder L r hr j.1).1
            (printedDirectLimitCoordinate S hc r hr j.1 (E.read r v) x)
            t (printedRungRank_le (L:=L) r hr (Nat.le_of_lt_succ j.2)))) := by
    exact (printedDirectLimitCoordinate_read S hc r hr j.1 (E.read r v)).bind (fun d =>
      printedFirstNameIndex_read (printedDiagramSpec S) L hc E
        (printedNameLift _ (scheduleLadder L r hr j.1).1 d t
          (printedRungRank_le (L:=L) r hr (Nat.le_of_lt_succ j.2))))
  have h (v : ℕ) : CountableFieldRead G (fun x => List.ofFn (fun j : Fin (n+1) =>
    printedFirstNameIndex (printedDiagramSpec S) L hc E x
      (printedNameLift _ (scheduleLadder L r hr j.1).1
        (printedDirectLimitCoordinate S hc r hr j.1 (E.read r v) x) t
        (printedRungRank_le (L:=L) r hr (Nat.le_of_lt_succ j.2))))) := by
    simpa only [List.ofFn_eq_map] using CountableFieldRead.listMap (H v) (List.finRange (n+1))
  exact (CountableFieldRead.listMap h w).map List.flatten

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectLimitWordNumbers_read

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

def printedDirectLimitRequest {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (b : NumberedWordBody (List ℕ)) (n : ℕ) (x : Diagram (printedDiagramSpec S)) :
    ℕ ⊕ NumberedSuccessorBody :=
  if h : n<b.1.length then .inl (b.1[n]'h)
  else .inr (printedDirectStartNumber b.1.length b.2.1 n (b.2.2.map (fun v=>
    printedStableLimitTag tag (E.read r v))),printedDirectLimitWordNumbers S hc E r hr b.2.2 n x,[])

theorem printedDirectLimitRequest_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (b : NumberedWordBody (List ℕ)) (n : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (printedDirectLimitRequest S hc tag E r hr b n) := by
  unfold printedDirectLimitRequest
  by_cases h : n<b.1.length
  · simp only [dite_eq_left h]
    exact CountableFieldRead.const _ _
  · simp only [dite_eq_right h]
    exact (printedDirectLimitWordNumbers_read S hc E r hr b.2.2 n).map (fun word=>
      (Sum.inr (printedDirectStartNumber b.1.length b.2.1 n
        (b.2.2.map (fun v=>printedStableLimitTag tag (E.read r v))),word,[]) : ℕ ⊕ NumberedSuccessorBody))

def printedDirectLimitRequest_test {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (n : ℕ) (x : Diagram (printedDiagramSpec S)) (b : ℕ ⊕ NumberedSuccessorBody) (j : ℕ) : Prop :=
  match b with
  | .inl t => j=t
  | .inr body =>
    let s := (actualAddressRung_predecessor S r hr n).1
    let t := (scheduleLadder L r hr n).1
    successorBodyRoster (printedDiagramSpec S) L hc s t (E.read s) (E.read t) x j=body

theorem printedDirectLimitRequest_unique {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (b : NumberedWordBody (List ℕ)) (n : ℕ) (x : Diagram (printedDiagramSpec S)) :
    ∃! j, printedDirectLimitRequest_test S hc E r hr n x
      (printedDirectLimitRequest S hc tag E r hr b n x) j := by
  unfold printedDirectLimitRequest
  by_cases h : n<b.1.length
  · simp only [dite_eq_left h,printedDirectLimitRequest_test]
    exact ⟨_,rfl,fun i hi=>hi⟩
  · simp only [dite_eq_right h,printedDirectLimitRequest_test]
    let D := printedDiagramSpec S
    let s := (actualAddressRung_predecessor S r hr n).1
    let t := (scheduleLadder L r hr n).1
    let A := printedDirectStartNumber b.1.length b.2.1 n
      (b.2.2.map (fun v=>printedStableLimitTag tag (E.read r v)))
    let w := printedDirectLimitWordNumbers S hc E r hr b.2.2 n x
    let body : NumberedSuccessorBody := (A,w,[])
    have hw (j : ℕ) (hj : j∈w) : firstAlphabetOccurrence D L hc (E.read t) x j=j := by
      unfold w printedDirectLimitWordNumbers at hj
      obtain ⟨v,hv,hv'⟩ := List.mem_flatMap.mp hj
      obtain ⟨k,hk⟩ := List.mem_ofFn.mp hv'
      rw [←hk]
      exact firstAlphabetOccurrence_idempotent D L hc (E.read t) x _
    have hb : LegalNumberedSuccessorBody D L hc s t (E.read s) (E.read t) x body := by
      refine ⟨?_,?_,?_⟩
      · simp [body,numberedLowerNames]
      · simp [body,numberedLowerNames]
      · simpa [body,numberedUpperNames] using hw
    have hs := successorBodyRoster_bijective D L hc s t (E.read s) (E.read t) x
    have hRange : body∈range (successorBodyRoster D L hc s t (E.read s) (E.read t) x) :=
      hs.2.symm ▸ hb
    obtain ⟨j,hj⟩ := hRange
    exact ⟨j,hj,fun l hl=>hs.1 (hl.trans hj.symm)⟩

/-- Literal physical branch, not a stored abstract path identifier.
Each next child is obtained from the actual earlier sibling roster. -/
def printedDirectCorpusLimitPath {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (i n : ℕ) : ℕ :=
  (printedDirectLimitRequest_unique S hc tag E r hr
    (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i) n x).choose

theorem printedDirectCorpusLimitPath_digit_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (i n j : ℕ) :
    printedDirectCorpusLimitPath S hc tag E r hr x i n=j ↔
    printedDirectLimitRequest_test S hc E r hr n x
      (printedDirectLimitRequest S hc tag E r hr
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i) n x) j := by
  let h := printedDirectLimitRequest_unique S hc tag E r hr
    (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i) n x
  change h.choose=j ↔ _
  exact ⟨fun e=>e ▸ h.choose_spec.1,fun hJ=>(h.choose_spec.2 _ hJ).symm⟩

theorem printedDirectCorpusLimitPath_digit_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (i n : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x => printedDirectCorpusLimitPath S hc tag E r hr x i n) := by
  let D := printedDiagramSpec S
  let G := printedGenericDiagrams D
  let body (x : Diagram D) := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
  have hB : CountableFieldRead G body := CountableFieldRead.of_fixed_on _
    (printedWordBodyRoster_borel_fibres D L hc (E.read r) (List ℕ) i)
    (fun x y=>printedWordBodyRoster_constant_on_generic D L hc (E.read r) _ x.2 y.2 i)
  let query (x : Diagram D) := printedDirectLimitRequest S hc tag E r hr (body x) n x
  have hQ : CountableFieldRead G query := hB.bind (fun b=>printedDirectLimitRequest_read S hc tag E r hr b n)
  let t := (scheduleLadder L r hr n).1
  let s := (actualAddressRung_predecessor S r hr n).1
  let row j := fun x : Diagram D => successorBodyRoster D L hc s t (E.read s) (E.read t) x j
  have hR (j : ℕ) : CountableFieldRead G (row j) := CountableFieldRead.of_fixed_on _
    (successorBodyRoster_borel_fibres D L hc s t (E.read s) (E.read t) j)
    (fun x y => successorBodyRoster_constant_on_generic D L hc s t (E.read s) (E.read t) x.2 y.2 j)
  have hT (j : ℕ) : CountableFieldRead G
      (fun x=>decide (printedDirectLimitRequest_test S hc E r hr n x (query x) j)) := by
    refine hQ.bind (g:=fun Q x=>decide (printedDirectLimitRequest_test S hc E r hr n x Q j)) (fun q=>?_)
    cases q with
    | inl v =>
      convert CountableFieldRead.const G (decide (j=v)) using 1
      funext x
      change @decide (j=v) (Classical.propDecidable _) = @decide (j=v) (instDecidableEqNat _ _)
      exact congrArg (@decide (j=v)) (Subsingleton.elim _ _)
    | inr b =>
      convert (hR j).map (fun b' => decide (b'=b)) using 1
      funext x
      change @decide (row j x=b) (Classical.propDecidable _) = decide (row j x=b)
      exact congrArg (@decide (row j x=b)) (Subsingleton.elim _ _)
  constructor
  · intro j
    have h : {x : Diagram D | printedDirectCorpusLimitPath S hc tag E r hr x i n=j} =
        {x : Diagram D | decide (printedDirectLimitRequest_test S hc E r hr n x (query x) j)=true} := by
      ext x
      simp only [mem_ofPred_eq,decide_eq_true_eq]
      exact printedDirectCorpusLimitPath_digit_iff S hc tag E r hr x i n j
    rw [h]
    exact (hT j).b true
  · intro j
    have h : {x : G | printedDirectCorpusLimitPath S hc tag E r hr x.1 i n=j} =
        {x : G | decide (printedDirectLimitRequest_test S hc E r hr n x.1 (query x.1) j)=true} := by
      ext x
      simp only [mem_ofPred_eq,decide_eq_true_eq]
      exact printedDirectCorpusLimitPath_digit_iff S hc tag E r hr x.1 i n j
    rw [h]
    exact (hT j).c true

theorem printedDirectCorpusLimitPath_measurable {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (i : ℕ) : Measurable (fun x=>printedDirectCorpusLimitPath S hc tag E r hr x i) :=
  measurable_pi_iff.mpr (fun n => measurable_to_countable' (printedDirectCorpusLimitPath_digit_read
    S hc tag E r hr i n).b)

theorem printedDirectCorpusLimitPath_continuous_generic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (i : ℕ) : Continuous (fun x : printedGenericDiagrams (printedDiagramSpec S) =>
      printedDirectCorpusLimitPath S hc tag E r hr x.1 i) :=
  continuous_pi (fun n => continuous_discrete_rng.mpr (fun j =>
    (printedDirectCorpusLimitPath_digit_read S hc tag E r hr i n).c j |>.2))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectCorpusLimitPath_measurable
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectCorpusLimitPath_continuous_generic

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order Topology
open scoped Classical
noncomputable section

/-- All three roster generators are now concrete. The admissible
bottom bank and global finite-bit lookup are fixed once for the
whole corpus, not chosen again as inputs or parameters vary. -/
def printedConcreteMasterCorpus {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool) :
    Diagram (printedDiagramSpec S) → Diagram (printedDiagramSpec S) :=
  printedMasterCorpus S hc E Q T (fun r hr x i => printedDirectCorpusLimitPath S hc tag E r hr x i)

theorem printedConcreteMasterCorpus_regular {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool) :
    Measurable (printedConcreteMasterCorpus S hc tag E Q T) ∧
      ContinuousOn (printedConcreteMasterCorpus S hc tag E Q T)
        (printedGenericDiagrams (printedDiagramSpec S)) :=
  ⟨printedMasterCorpus_measurable S hc E Q T _ (printedDirectCorpusLimitPath_measurable S hc tag E),
    printedMasterCorpus_continuous_generic S hc E Q T _ (printedDirectCorpusLimitPath_continuous_generic S hc tag E)⟩

/-- Decode a named limit path digit through the actual earlier
sibling roster: continuation indices are never interpreted as
abstract independent tree coordinates. -/
theorem printedDirectCorpusLimitPath_afterPrefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (i n : ℕ)
    (h : (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i).1.length≤n) :
    let b := printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i
    let s := (actualAddressRung_predecessor S r hr n).1
    let t := (scheduleLadder L r hr n).1
    successorBodyRoster (printedDiagramSpec S) L hc s t (E.read s) (E.read t) x
      (printedDirectCorpusLimitPath S hc tag E r hr x i n) =
      (printedDirectStartNumber b.1.length b.2.1 n (b.2.2.map (fun v=>
        printedStableLimitTag tag (E.read r v))),
        printedDirectLimitWordNumbers S hc E r hr b.2.2 n x,[]) := by
  have e := (printedDirectCorpusLimitPath_digit_iff S hc tag E r hr x i n _).mp rfl
  simpa only [printedDirectLimitRequest,printedDirectLimitRequest_test,dite_eq_right (not_lt_of_ge h)] using e

theorem printedDirectCorpusLimitPath_beforePrefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (i n : ℕ)
    (h : n<(printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i).1.length) :
    printedDirectCorpusLimitPath S hc tag E r hr x i n =
      (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i).1[n]'h := by
  have e := (printedDirectCorpusLimitPath_digit_iff S hc tag E r hr x i n _).mp rfl
  simpa only [printedDirectLimitRequest,printedDirectLimitRequest_test,dite_eq_left h] using e

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_regular
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectCorpusLimitPath_afterPrefix

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem vertexEq_shapeCast {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    (r : Rank a) (c : Shape r) (h : D.shape r=c) (i j : ℕ) :
    vertexEq D x y r i j ↔
      shapeEq c (fun q => vertexEq D x y q.1)
        (Eq.mp (congrArg Shape.Entry h) (x r i)) (Eq.mp (congrArg Shape.Entry h) (y r j)) i j := by
  subst c
  exact vertexEq_unfold D x y r i j

theorem printedNameEq_rebase {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {x y : Diagram D} {s : Rank a}
    {p q u v : PrintedAlphabetName D s} (h : AlphabetNameEq D x y p q) (g : AlphabetNameEq D x y u v) :
    AlphabetNameEq D x x p u ↔ AlphabetNameEq D y y q v := by
  exact ⟨fun e => alphabetNameEq_trans D L hc (alphabetNameEq_symm D L hc h)
      (alphabetNameEq_trans D L hc e g),
    fun e => alphabetNameEq_trans D L hc h
      (alphabetNameEq_trans D L hc e (alphabetNameEq_symm D L hc g))⟩

theorem printedSuccessorLetterValue_semantic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {x y : Diagram D}
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (hP : Prefix D r.1 x y)
    (u v : PrintedAlphabetName D r) (p q : PrintedAlphabetName D s)
    (hU : AlphabetNameEq D x y u v) (hL : AlphabetNameEq D x y p q) :
    u.successorTag=v.successorTag ∧
      printedSuccessorLetterValue D r s hs hlt pa h x u p =
        printedSuccessorLetterValue D r s hs hlt pa h y v q := by
  cases u with
  | actual _ i =>
    cases v with
    | actual _ j =>
      refine ⟨rfl,?_⟩
      have he := (vertexEq_shapeCast D x y r _ h i j).mp ((alphabetNameEq_actual D x y r i j).mp hU)
      exact (printedActualRho_iff_shapeEq D L hc (⟨s,hlt⟩ : Before r) hs hP pa _ _ i j).mpr he p q hL
    | dummy => simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq] at hU
    | marker => simp [AlphabetNameEq,PrintedAlphabetName.code] at hU
  | dummy =>
    cases v with
    | actual _ j => simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq] at hU
    | dummy => exact ⟨rfl,rfl⟩
    | marker => simp [AlphabetNameEq,PrintedAlphabetName.code] at hU
  | @marker _ t ht u =>
    cases v with
    | actual _ j => simp [AlphabetNameEq,PrintedAlphabetName.code] at hU
    | dummy => simp [AlphabetNameEq,PrintedAlphabetName.code] at hU
    | @marker _ t' ht' v =>
      have h₀ : t=s := printedMarkerFromSuccessor_predecessor D r s hs hlt pa h ht
      have h₁ : t'=s := printedMarkerFromSuccessor_predecessor D r s hs hlt pa h ht'
      subst t
      subst t'
      have hM := (alphabetNameEq_marker_iff D x y ht ht' u v).mp hU
      refine ⟨rfl,?_⟩
      change (if AlphabetNameEq D x x p u then 1 else 0) =
        (if AlphabetNameEq D y y q v then 1 else 0)
      exact if_congr (printedNameEq_rebase D L hc hL hM) rfl rfl

theorem printedSuccessorWordProfile_semantic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {x y : Diagram D}
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (hP : Prefix D r.1 x y)
    {b c : List (PrintedAlphabetName D r)} {U V : List (PrintedAlphabetName D s)}
    (hB : List.Forall₂ (AlphabetNameEq D x y) b c)
    (hU : List.Forall₂ (AlphabetNameEq D x y) U V) :
    printedSuccessorWordProfile D r s hs hlt pa h x b U =
      printedSuccessorWordProfile D r s hs hlt pa h y c V := by
  have fields (p q : PrintedAlphabetName D r) (hp : AlphabetNameEq D x y p q) :
      (p.successorTag,U.map (printedSuccessorLetterValue D r s hs hlt pa h x p)) =
      (q.successorTag,V.map (printedSuccessorLetterValue D r s hs hlt pa h y q)) := by
    apply Prod.ext
    · cases p <;> cases q <;> simp_all [PrintedAlphabetName.successorTag,AlphabetNameEq,PrintedAlphabetName.code,
        alphabetLeafEq]
    · change U.map (printedSuccessorLetterValue D r s hs hlt pa h x p) =
        V.map (printedSuccessorLetterValue D r s hs hlt pa h y q)
      induction hU with
      | nil => rfl
      | @cons u v us vs hu hl' ih' =>
        simp only [List.map_cons,List.cons.injEq]
        exact ⟨(printedSuccessorLetterValue_semantic D L hc r s hs hlt pa h hP p q u v hp hu).2,ih'⟩
  unfold printedSuccessorWordProfile
  induction hB with
  | nil => rfl
  | cons hp hl ih => simp only [List.map_cons,fields _ _ hp,ih]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorWordProfile_semantic

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedSemanticKeyPositions_semantic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {x y : Diagram D}
    {s : Rank a} {p q : PrintedAlphabetName D s} {U V : List (PrintedAlphabetName D s)}
    (hp : AlphabetNameEq D x y p q) (h : List.Forall₂ (AlphabetNameEq D x y) U V) :
    printedSemanticKeyPositions D x p U = printedSemanticKeyPositions D y q V := by
  unfold printedSemanticKeyPositions
  suffices h' : ∀ n, ((U.zipIdx n).filter (fun t=>decide (AlphabetNameEq D x x p t.1))).map Prod.snd =
      ((V.zipIdx n).filter (fun t=>decide (AlphabetNameEq D y y q t.1))).map Prod.snd from h' 0
  induction h with
  | nil => intro n; rfl
  | @cons u v us vs hv ht ih =>
    intro n
    have eq := printedNameEq_rebase D L hc hp hv
    by_cases h : AlphabetNameEq D x x p u
    · have h' := eq.mp h
      simp [List.zipIdx_cons,h,h',ih]
    · have h' := mt eq.mpr h
      simp [List.zipIdx_cons,h,h',ih]

abbrev PrintedUpperFieldTriples {a : Ordinal.{u}} (D : DiagramSpec a) (r s : Rank a) :=
  PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r)

def PrintedLiteralTriplesCorrespond {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    {r s : Rank a} (b c : PrintedUpperFieldTriples D r s) : Prop :=
  AlphabetNameEq D x y b.1 c.1 ∧ b.2.1=c.2.1 ∧
    List.Forall₂ (AlphabetNameEq D x y) b.2.2 c.2.2

def PrintedLiteralFieldsCorrespond {a : Ordinal.{u}} (D : DiagramSpec a) (x y : Diagram D)
    {r s : Rank a} (b c : PrintedLiteralSuccessorFields D r s) : Prop :=
  b.1=c.1 ∧ b.2.1=c.2.1 ∧
  List.Forall₂ (AlphabetNameEq D x y) b.2.2.1 c.2.2.1 ∧
  List.Forall₂ (AlphabetNameEq D x y) b.2.2.2.1 c.2.2.2.1 ∧
  List.Forall₂ (PrintedLiteralTriplesCorrespond D x y) b.2.2.2.2 c.2.2.2.2

theorem printedLiteralRestriction_semantic {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {x y : Diagram D}
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (hP : Prefix D r.1 x y)
    {b c : PrintedLiteralSuccessorFields D r s} {U V : List (PrintedAlphabetName D s)}
    (hB : PrintedLiteralFieldsCorrespond D x y b c)
    (hU : List.Forall₂ (AlphabetNameEq D x y) U V) :
    printedLiteralRestriction D r s hs hlt pa h x b U =
      printedLiteralRestriction D r s hs hlt pa h y c V := by
  obtain ⟨hm,hl,hPar,hMain,hTrips⟩ := hB
  let wp := fun (x : Diagram D) Word Test => printedSuccessorWordProfile D r s hs hlt pa h x Word Test
  let trX (t : PrintedUpperFieldTriples D r s) :=
    (printedSemanticKeyPositions D x t.1 U,t.2.1,wp x t.2.2 U)
  let trY (t : PrintedUpperFieldTriples D r s) :=
    (printedSemanticKeyPositions D y t.1 V,t.2.1,wp y t.2.2 V)
  have hw {l k : List (PrintedAlphabetName D r)} (e : List.Forall₂ (AlphabetNameEq D x y) l k) :
      wp x l U=wp y k V :=
    printedSuccessorWordProfile_semantic D L hc r s hs hlt pa h hP e hU
  have hMap : ∀ {us vs : List (PrintedUpperFieldTriples D r s)},
      List.Forall₂ (PrintedLiteralTriplesCorrespond D x y) us vs → us.map trX=vs.map trY := by
    intro us vs hv
    induction hv with
    | nil => rfl
    | @cons u v us vs huv ht ih =>
      obtain ⟨he,hp,ho⟩ := huv
      have e : trX u=trY v := Prod.ext
        (printedSemanticKeyPositions_semantic D L hc he hU) (Prod.ext hp (hw ho))
      simp only [List.map_cons,e,ih]
  have ht := hMap hTrips
  unfold printedLiteralRestriction
  change (b.1,b.2.1,wp x b.2.2.1 U,wp x b.2.2.2.1 U,
      (b.2.2.2.2.map trX).filter (fun t=> !t.1.isEmpty)) =
    (c.1,c.2.1,wp y c.2.2.1 V,wp y c.2.2.2.1 V,
      (c.2.2.2.2.map trY).filter (fun t=> !t.1.isEmpty))
  rw [hm,hl,hw hPar,hw hMain,ht]

theorem printedCorpusSuccessorBit_semantic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs pa)
    (x y : Diagram (printedDiagramSpec S)) (i j k l : ℕ)
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hB : PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
      (printedLiteralSuccessorFields_at S hc E r s pa x i)
      (printedLiteralSuccessorFields_at S hc E r s pa y k))
    (hL : (renderedPrintedOutput S hc E x s j).label=(renderedPrintedOutput S hc E y s l).label)
    (hU : List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y)
      (renderedPrintedOutput S hc E x s j).word (renderedPrintedOutput S hc E y s l).word) :
    printedCorpusSuccessorBit S hc E T r s hs hlt pa h x i j =
      printedCorpusSuccessorBit S hc E T r s hs hlt pa h y k l := by
  unfold printedCorpusSuccessorBit
  dsimp only
  rw [hL,printedLiteralRestriction_semantic _ L hc r s hs hlt pa h hP hB hU]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLiteralRestriction_semantic
#print axioms InvariantsUniversality.Chapter4.Interval.printedCorpusSuccessorBit_semantic

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The initial raw path and the start header are actually read back
from the generated branch in one corpus. No assumption that the
input rank rosters are injective is used here. -/
theorem printedDirectCorpusLimitPath_recovers_header {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (h : printedDirectCorpusLimitPath S hc tag E r hr x i =
      printedDirectCorpusLimitPath S hc tag E r hr x j) :
    let b := printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i
    let c := printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x j
    b.1=c.1 ∧ b.2.1=c.2.1 ∧
      b.2.2.map (fun v=>printedStableLimitTag tag (E.read r v)) =
        c.2.2.map (fun v=>printedStableLimitTag tag (E.read r v)) := by
  let b := printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i
  let c := printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x j
  let tags : List ℕ→List ℕ := List.map (fun v=>printedStableLimitTag tag (E.read r v))
  have he (n : ℕ) (hb : b.1.length≤n) (hc' : c.1.length≤n) :
      printedDirectStartNumber b.1.length b.2.1 n (tags b.2.2) =
        printedDirectStartNumber c.1.length c.2.1 n (tags c.2.2) := by
    have hi := printedDirectCorpusLimitPath_afterPrefix S hc tag E r hr x i n hb
    have hj := printedDirectCorpusLimitPath_afterPrefix S hc tag E r hr x j n hc'
    dsimp only at hi hj
    rw [h] at hi
    exact congrArg (fun x : NumberedSuccessorBody=>x.1) (hi.symm.trans hj)
  have hl : b.1.length=c.1.length := by
    rcases lt_trichotomy b.1.length c.1.length with hlt|hEq|hgt
    · have e := he _ hlt.le le_rfl
      simp [printedDirectStartNumber,ne_of_gt hlt] at e
    · exact hEq
    · have e := he _ le_rfl hgt.le
      simp [printedDirectStartNumber,ne_of_gt hgt] at e
  have hr' : b.1=c.1 := by
    refine List.ext_get_iff.mpr ⟨hl,fun n hn hn' => ?_⟩
    have ei := printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr x i n hn
    have ej := printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr x j n hn'
    exact ei.symm.trans ((congrFun h n).trans ej)
  have e := he b.1.length le_rfl hl.ge
  have e' : printedDirectStartNumber b.1.length b.2.1 b.1.length (tags b.2.2) =
      printedDirectStartNumber b.1.length c.2.1 b.1.length (tags c.2.2) := by
    simpa only [←hl] using e
  exact ⟨hr',printedDirectStartNumber_start_inject b.1.length b.2.1 c.2.1 _ _ e'⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectCorpusLimitPath_recovers_header

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- A common predecessor alphabet reads back successor letters, not
merely successor labels. The lower equality is semantic: the two
raw enumerations, including all repetitions, are independent. -/
theorem printedSuccessorLetterValue_complete {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {x y : Diagram D}
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (hP : Prefix D r.1 x y)
    (u v : PrintedAlphabetName D r) :
    AlphabetNameEq D x y u v ↔ u.successorTag=v.successorTag ∧
      ∀ p q : PrintedAlphabetName D s, AlphabetNameEq D x y p q →
        printedSuccessorLetterValue D r s hs hlt pa h x u p =
          printedSuccessorLetterValue D r s hs hlt pa h y v q := by
  constructor
  · intro hu
    obtain ⟨q,hq⟩ := printedNameCounterpart_below_prefix D hP hlt (.dummy s)
    exact ⟨(printedSuccessorLetterValue_semantic D L hc r s hs hlt pa h hP u v _ q hu hq).1,
      fun p q hq => (printedSuccessorLetterValue_semantic D L hc r s hs hlt pa h hP u v p q hu hq).2⟩
  · rintro ⟨htag,htest⟩
    cases u with
    | actual _ i =>
      cases v with
      | actual _ j =>
        apply (alphabetNameEq_actual D x y r i j).mpr
        apply (vertexEq_shapeCast D x y r _ h i j).mpr
        exact (printedActualRho_iff_shapeEq D L hc (⟨s,hlt⟩ : Before r) hs hP pa _ _ i j).mp htest
      | dummy => simp [PrintedAlphabetName.successorTag] at htag
      | marker => simp [PrintedAlphabetName.successorTag] at htag
    | dummy =>
      cases v with
      | actual => simp [PrintedAlphabetName.successorTag] at htag
      | dummy => exact ⟨rfl,rfl,trivial⟩
      | marker => simp [PrintedAlphabetName.successorTag] at htag
    | @marker _ t ht u =>
      cases v with
      | actual => simp [PrintedAlphabetName.successorTag] at htag
      | dummy => simp [PrintedAlphabetName.successorTag] at htag
      | @marker _ t' ht' v =>
        have h₀ : t=s := printedMarkerFromSuccessor_predecessor D r s hs hlt pa h ht
        have h₁ : t'=s := printedMarkerFromSuccessor_predecessor D r s hs hlt pa h ht'
        subst t
        subst t'
        apply (alphabetNameEq_marker_iff D x y ht ht' u v).mpr
        obtain ⟨q,hq⟩ := printedNameCounterpart_below_prefix D hP hlt u
        have e := htest u q hq
        change (if AlphabetNameEq D x x u u then 1 else 0) =
          (if AlphabetNameEq D y y q v then 1 else 0) at e
        have hv : AlphabetNameEq D y y q v := by
          by_contra hn
          simp [alphabetNameEq_refl D L hc,hn] at e
        exact alphabetNameEq_trans D L hc hq hv

/-- For two distinct ordered words, already zero tests (tags/length)
or one common predecessor letter witnesses the difference. This is
the actual local readout used when separating ordinary neighbors
immediately below a successor split. -/
theorem printedSuccessorWord_finite_separation {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {x y : Diagram D}
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (hP : Prefix D r.1 x y)
    (b c : List (PrintedAlphabetName D r))
    (hn : ¬ List.Forall₂ (AlphabetNameEq D x y) b c) :
    ∃ U V : List (PrintedAlphabetName D s), U.length≤1 ∧
      List.Forall₂ (AlphabetNameEq D x y) U V ∧
      printedSuccessorWordProfile D r s hs hlt pa h x b U ≠
        printedSuccessorWordProfile D r s hs hlt pa h y c V := by
  let w (z : Diagram D) b U := printedSuccessorWordProfile D r s hs hlt pa h z b U
  change ∃ U V, U.length≤1 ∧ List.Forall₂ (AlphabetNameEq D x y) U V ∧ w x b U≠w y c V
  induction b generalizing c with
  | nil =>
    cases c with
    | nil => exact False.elim (hn .nil)
    | cons v vs => exact ⟨[],[],by simp,.nil,by simp [w,printedSuccessorWordProfile]⟩
  | cons u us ih =>
    cases c with
    | nil => exact ⟨[],[],by simp,.nil,by simp [w,printedSuccessorWordProfile]⟩
    | cons v vs =>
      by_cases hl : AlphabetNameEq D x y u v
      · obtain ⟨U,V,hLen,hU,hne⟩ := ih vs (fun htail => hn (.cons hl htail))
        refine ⟨U,V,hLen,hU,fun he => hne ?_⟩
        exact (List.cons.inj he).2
      · have hh := mt (printedSuccessorLetterValue_complete D L hc r s hs hlt pa h hP u v).mpr hl
        by_cases ht : u.successorTag=v.successorTag
        · push_neg at hh
          obtain ⟨p,q,hq,hd⟩ := hh ht
          refine ⟨[p],[q],by simp,.cons hq .nil,fun he => hd ?_⟩
          exact (List.cons.inj (congrArg Prod.snd (List.cons.inj he).1)).1
        · refine ⟨[],[],by simp,.nil,fun he => ht ?_⟩
          exact congrArg Prod.fst (List.cons.inj he).1

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorLetterValue_complete
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorWord_finite_separation
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedBottomNameReal_complete {a : Ordinal.{u}} (D : DiagramSpec a)
    (r : Rank a) (hr : r.1=0) (h : D.shape r=.base hr) (x y : Diagram D)
    (u v : PrintedAlphabetName D r) :
    printedBottomNameReal D r hr h x u = printedBottomNameReal D r hr h y v ↔
      AlphabetNameEq D x y u v := by
  cases u with
  | marker hm _ => simp [printedAllowsMarker,h] at hm
  | dummy =>
    cases v with
    | marker hm _ => simp [printedAllowsMarker,h] at hm
    | dummy => exact iff_of_true rfl ⟨rfl,rfl,trivial⟩
    | actual _ j =>
      have h₀ : ¬ (printedBottomNameReal D r hr h x (.dummy r) =
          printedBottomNameReal D r hr h y (.actual r j)) :=
        fun e => by have z := congrFun e 0; simp [printedBottomNameReal] at z
      exact iff_of_false h₀ (by simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq])
  | actual _ i =>
    cases v with
    | marker hm _ => simp [printedAllowsMarker,h] at hm
    | dummy =>
      have h₀ : ¬ (printedBottomNameReal D r hr h x (.actual r i) =
          printedBottomNameReal D r hr h y (.dummy r)) :=
        fun e => by have z := congrFun e 0; simp [printedBottomNameReal] at z
      exact iff_of_false h₀ (by simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq])
    | actual _ j =>
      rw [alphabetNameEq_actual,vertexEq_shapeCast D x y r _ h i j]
      change _ ↔ ((Eq.mp (congrArg Shape.Entry h) (x r i) : PrintedCantor) =
        Eq.mp (congrArg Shape.Entry h) (y r j))
      refine ⟨fun e => funext (fun n=>congrFun e (n+1)),fun e=>?_⟩
      funext n
      cases n with
      | zero => rfl
      | succ n => exact congrFun e n

theorem printedBottomEncodeCast {Q : PrintedBottomWordCode} {m n k j : ℕ}
    (hm : m=k) (hl : n=j) (f : Fin j→PrintedCantor) :
    Q.encode m n (fun u=>f (Fin.cast hl u))=Q.encode k j f := by
  subst k
  subst j
  rfl

theorem printedBottomBodyReal_complete {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) (b c : NumberedWordBody Unit) :
    printedBottomBodyReal S E Q r hr h x b = printedBottomBodyReal S E Q r hr h y c ↔
      b.2.1=c.2.1 ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y)
        (b.2.2.map (E.read r)) (c.2.2.map (E.read r)) := by
  rw [List.forall₂_iff_get]
  simp only [List.length_map,List.get_eq_getElem,List.getElem_map]
  unfold printedBottomBodyReal
  constructor
  · intro e
    have hv : (b.2.1,b.2.2.length)=(c.2.1,c.2.2.length) := by
      by_contra hn
      exact (Set.disjoint_left.mp (Q.disjoint_slices _ _ _ _ hn)) ⟨_,rfl⟩ ⟨_,e.symm⟩
    have hm := congrArg Prod.fst hv
    have hl := congrArg Prod.snd hv
    refine ⟨hm,hl,fun j hj hk => (printedBottomNameReal_complete _ r hr h x y _ _).mp ?_⟩
    have xe := e.trans (printedBottomEncodeCast hm hl
      (fun k=>printedBottomNameReal _ r hr h y (E.read r (c.2.2.get k)))).symm
    exact congrFun (Q.each_injective _ _ xe) ⟨j,hj⟩
  · rintro ⟨hm,hl,hE⟩
    have xE : (fun k : Fin b.2.2.length =>
        printedBottomNameReal _ r hr h x (E.read r (b.2.2.get k))) =
      (fun k=>printedBottomNameReal _ r hr h y (E.read r (c.2.2.get (Fin.cast hl k)))) := by
      funext k
      exact (printedBottomNameReal_complete _ r hr h x y _ _).mpr (hE k.1 k.2 (Fin.cast hl k).2)
    rw [xE]
    exact printedBottomEncodeCast (Q:=Q) hm hl
      (fun k=>printedBottomNameReal _ r hr h y (E.read r (c.2.2.get k)))

/-- A limit alphabet letter is exactly its tag and all rung coordinates,
with semantic equality in each lower alphabet (not raw index equality). -/
theorem printedDirectLimitCoordinate_complete {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (r : Rank a) (hr : IsSuccLimit r.1) (x y : Diagram (printedDiagramSpec S))
    (u v : PrintedAlphabetName (printedDiagramSpec S) r) :
    AlphabetNameEq (printedDiagramSpec S) x y u v ↔
    printedStableLimitTag tag u=printedStableLimitTag tag v ∧
      ∀ n, AlphabetNameEq (printedDiagramSpec S) x y
        (printedDirectLimitCoordinate S hc r hr n u x) (printedDirectLimitCoordinate S hc r hr n v y) := by
  let D := printedDiagramSpec S
  cases u with
  | dummy =>
    cases v with
    | dummy => exact iff_of_true ⟨rfl,rfl,trivial⟩ ⟨rfl,fun _=>⟨rfl,rfl,trivial⟩⟩
    | actual => simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq,printedStableLimitTag]
    | marker => simp [AlphabetNameEq,PrintedAlphabetName.code,printedStableLimitTag]
  | actual _ i =>
    cases v with
    | dummy => simp [AlphabetNameEq,PrintedAlphabetName.code,alphabetLeafEq,printedStableLimitTag]
    | actual _ j =>
      rw [alphabetNameEq_actual,vertexEq_shapeCast D x y r _ (scheduleShape_limit S r hr) i j]
      simp only [printedStableLimitTag,true_and,printedDirectLimitCoordinate,alphabetNameEq_actual]
      rfl
    | marker => simp [AlphabetNameEq,PrintedAlphabetName.code,printedStableLimitTag]
  | @marker _ t ht u =>
    cases v with
    | actual => simp [AlphabetNameEq,PrintedAlphabetName.code,printedStableLimitTag]
    | dummy => simp [AlphabetNameEq,PrintedAlphabetName.code,printedStableLimitTag]
    | @marker _ t' ht' v =>
      by_cases he : t=t'
      · subst t'
        rw [alphabetNameEq_marker_iff]
        constructor
        · intro hU
          refine ⟨rfl,fun n=>?_⟩
          let t₀ : Before r := ⟨t,printedAllowsMarker_lt _ ht⟩
          by_cases hn : n=printedFirstDominatingRung (L:=L) hc r hr t₀
          · dsimp only [printedDirectLimitCoordinate]
            rw [dif_pos hn,dif_pos hn]
            exact (printedNameLift_preserves_reflects D x y t _ _ u v).mpr hU
          · dsimp only [printedDirectLimitCoordinate]
            rw [dif_neg hn,dif_neg hn]
            exact ⟨rfl,rfl,trivial⟩
        · rintro ⟨_,hq⟩
          let t₀ : Before r := ⟨t,printedAllowsMarker_lt _ ht⟩
          have e := hq (printedFirstDominatingRung (L:=L) hc r hr t₀)
          dsimp only [printedDirectLimitCoordinate] at e
          rw [dif_pos rfl,dif_pos rfl] at e
          exact (printedNameLift_preserves_reflects D x y t _ _ u v).mp e
      · exact iff_of_false (fun h=>he (alphabetNameEq_marker_rank D x y ht ht' u v h))
          (fun e=>he (tag.injective (Nat.add_right_cancel e.1)))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedBottomBodyReal_complete
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectLimitCoordinate_complete
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedFirstNameIndex_complete {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (p q : PrintedAlphabetName D r) :
    printedFirstNameIndex D L hc E x p=printedFirstNameIndex D L hc E x q ↔
      AlphabetNameEq D x x p q := by
  rw [printedFirstNameIndex_exact,printedFirstNameIndex_exact]
  rw [Subtype.val_inj,Equiv.apply_eq_iff_eq]
  exact Quotient.eq

theorem printedEqualBlockLists {α β γ : Type*} {k : ℕ} (hk : k≠0)
    (a : α→List γ) (b : β→List γ) (ha : ∀ x, (a x).length=k)
    (hb : ∀ y, (b y).length=k) (U : List α) (V : List β) :
    U.flatMap a=V.flatMap b → List.Forall₂ (fun x y=>a x=b y) U V := by
  induction U generalizing V with
  | nil =>
    cases V with
    | nil => exact fun _=>.nil
    | cons y ys =>
      intro h
      have e := congrArg List.length h
      simp [hb] at e
      omega
  | cons x xs ih =>
    cases V with
    | nil =>
      intro h
      have e := congrArg List.length h
      simp [ha] at e
      omega
    | cons y ys =>
      intro h
      simp only [List.flatMap_cons] at h
      have e := congrArg (List.take k) h
      have t := congrArg (List.drop k) h
      have e₁ : (a x ++ xs.flatMap a).take k=a x := by
        simpa only [ha] using (List.take_left (l₁:=a x) (l₂:=xs.flatMap a))
      have e₂ : (b y ++ ys.flatMap b).take k=b y := by
        simpa only [hb] using (List.take_left (l₁:=b y) (l₂:=ys.flatMap b))
      have t₁ : (a x ++ xs.flatMap a).drop k=xs.flatMap a := by
        simpa only [ha] using (List.drop_left (l₁:=a x) (l₂:=xs.flatMap a))
      have t₂ : (b y ++ ys.flatMap b).drop k=ys.flatMap b := by
        simpa only [hb] using (List.drop_left (l₁:=b y) (l₂:=ys.flatMap b))
      exact .cons (e₁.symm.trans (e.trans e₂)) (ih _ (t₁.symm.trans (t.trans t₂)))

def printedDirectLimitWordBlock {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (n v : ℕ) : List ℕ :=
  List.ofFn (fun j : Fin (n+1) =>
    let t := (scheduleLadder L r hr n).1
    let s := (scheduleLadder L r hr j.1).1
    let d := printedDirectLimitCoordinate S hc r hr j.1 (E.read r v) x
    printedFirstNameIndex (printedDiagramSpec S) L hc E x
      (printedNameLift _ s d t (printedRungRank_le (L:=L) r hr (Nat.le_of_lt_succ j.2))))

theorem printedDirectLimitWordNumber_singleCoordinate {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (n j v u : ℕ) (hj : j≤n)
    (h : printedDirectLimitWordBlock S hc E r hr x n v =
      printedDirectLimitWordBlock S hc E r hr x n u) :
    AlphabetNameEq (printedDiagramSpec S) x x
      (printedDirectLimitCoordinate S hc r hr j (E.read r v) x)
      (printedDirectLimitCoordinate S hc r hr j (E.read r u) x) := by
  let D := printedDiagramSpec S
  let s := (scheduleLadder L r hr j).1
  let t := (scheduleLadder L r hr n).1
  let d := printedDirectLimitCoordinate S hc r hr j (E.read r v) x
  let e := printedDirectLimitCoordinate S hc r hr j (E.read r u) x
  have H : ∀ (v : ℕ), j < (printedDirectLimitWordBlock S hc E r hr x n v).length := by
    intro v
    simpa only [printedDirectLimitWordBlock,List.length_ofFn] using Nat.lt_succ_of_le hj
  have he : (printedDirectLimitWordBlock S hc E r hr x n v)[j]'(H v) =
      (printedDirectLimitWordBlock S hc E r hr x n u)[j]'(H u) := by
    exact List.getElem_of_eq h (H v)
  have hN : printedFirstNameIndex D L hc E x (printedNameLift D s d t (printedRungRank_le r hr hj)) =
      printedFirstNameIndex D L hc E x (printedNameLift D s e t (printedRungRank_le r hr hj)) := by
    simpa only [printedDirectLimitWordBlock,List.getElem_ofFn] using he
  exact (printedNameLift_preserves_reflects D x x s t _ d e).mp
    ((printedFirstNameIndex_complete D L hc E x _ _).mp hN)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectLimitWordNumber_singleCoordinate
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The numeral-to-branch roster is injective on every raw diagram.
This proves recovery of the full word, not only its last-start
header, and uses first occurrences to eliminate repeated names. -/
theorem printedDirectCorpusLimitPath_injective {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) :
    Injective (printedDirectCorpusLimitPath S hc tag E r hr x) := by
  let D := printedDiagramSpec S
  let F := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  let tags := List.map (fun v=>printedStableLimitTag tag (E.read r v))
  intro i j h
  obtain ⟨hp,hm,ht⟩ :=
    printedDirectCorpusLimitPath_recovers_header S hc tag E r hr x i j h
  change (F i).1=(F j).1 at hp
  change (F i).2.1=(F j).2.1 at hm
  change tags (F i).2.2=tags (F j).2.2 at ht
  have hl : (F i).2.2.length=(F j).2.2.length := by
    simpa only [tags,List.length_map] using congrArg List.length ht
  have hlift (n : ℕ) (hn : (F i).1.length≤n) :
      (F i).2.2.flatMap (printedDirectLimitWordBlock S hc E r hr x n) =
      (F j).2.2.flatMap (printedDirectLimitWordBlock S hc E r hr x n) := by
    have ei := printedDirectCorpusLimitPath_afterPrefix S hc tag E r hr x i n hn
    have ej := printedDirectCorpusLimitPath_afterPrefix S hc tag E r hr x j n (hp ▸ hn)
    dsimp only at ei ej
    rw [h] at ei
    exact congrArg (fun p : NumberedSuccessorBody=>p.2.1) (ei.symm.trans ej)
  have hB (u : ℕ) : LegalNumberedWordBody D L hc (E.read r) x (F u) := by
    have hh := (printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).2
    have hm : F u ∈ range F := mem_range_self u
    rw [hh] at hm
    exact hm
  have hw : (F i).2.2=(F j).2.2 := by
    refine List.ext_get_iff.mpr ⟨hl,fun k hk hk' => ?_⟩
    let v := (F i).2.2.get ⟨k,hk⟩
    let u := (F j).2.2.get ⟨k,hk'⟩
    have ht0 : printedStableLimitTag tag (E.read r v)=printedStableLimitTag tag (E.read r u) := by
      have hT := List.getElem_of_eq ht (i:=k) (by simpa [tags] using hk)
      simpa only [tags,v,u,List.getElem_map,List.get_eq_getElem] using hT
    have hEq : AlphabetNameEq D x x (E.read r v) (E.read r u) := by
      refine (printedDirectLimitCoordinate_complete S hc tag r hr x x _ _).mpr ⟨ht0,fun m => ?_⟩
      let n := max m (F i).1.length
      let f := printedDirectLimitWordBlock S hc E r hr x n
      have hn (l : ℕ) : (f l).length=n+1 := by simp [f,printedDirectLimitWordBlock]
      have hProfiles := printedEqualBlockLists (Nat.succ_ne_zero n) f f hn hn _ _
        (hlift n (le_max_right _ _))
      exact printedDirectLimitWordNumber_singleCoordinate S hc E r hr x n m v u (le_max_left _ _)
        (hProfiles.get hk hk')
    have hv := hB i v (List.get_mem _ _)
    have hu := hB j u (List.get_mem _ _)
    calc
      v = firstAlphabetOccurrence D L hc (E.read r) x v := hv.symm
      _ = firstAlphabetOccurrence D L hc (E.read r) x u :=
        (firstAlphabetOccurrence_eq_iff D L hc (E.read r) x _ _).mpr hEq
      _ = u := hu
  exact (printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).1
    (Prod.ext hp (Prod.ext hm hw))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectCorpusLimitPath_injective
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def ordinaryBottomCode {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (j : ℕ) : Prop :=
  let b := fixedNumberedWordBodies Unit j
  LegalNumberedWordBody D L hc (E.read r) x b ∧ b.2.2 ≠ []

theorem ordinaryBottomCode_unbounded {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (k : ℕ) : ∃ n ≥ k, ordinaryBottomCode D L hc E (r:=r) x n := by
  let i := firstAlphabetOccurrence D L hc (E.read r) x (surjInv (E.onto r) (.dummy r))
  have hi : firstAlphabetOccurrence D L hc (E.read r) x i = i :=
    firstAlphabetOccurrence_idempotent D L hc (E.read r) x _
  let f := fixedNumberedWordBodies Unit
  have hInf : (range (fun m : ℕ => f.symm ((),m,[i]))).Infinite :=
    infinite_range_of_injective (fun _ _ h => congrArg (fun q => q.2.1) (f.symm.injective h))
  obtain ⟨n,⟨m,rfl⟩,hk⟩ := hInf.exists_gt k
  exact ⟨_,hk.le,by simpa [ordinaryBottomCode,f,LegalNumberedWordBody] using hi⟩

/-- Reserve slots are fixed BEFORE observing the raw input. The
remaining slots enumerate precisely the legal nonempty words. -/
def reserveReadyBottomBody {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) : ℕ ⊕ ℕ → NumberedWordBody Unit
  | .inl m => ((),m,[])
  | .inr n => fixedNumberedWordBodies Unit
    (activeRosterIndex (ordinaryBottomCode D L hc E (r:=r))
      (ordinaryBottomCode_unbounded D L hc E (r:=r)) x n)

theorem reserveReadyBottomBody_ordinary {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (n : ℕ) :
    let body := reserveReadyBottomBody D L hc E (r:=r) x (.inr n)
    LegalNumberedWordBody D L hc (E.read r) x body ∧ body.2.2 ≠ [] :=
  activeRosterIndex_active (ordinaryBottomCode D L hc E (r:=r))
    (ordinaryBottomCode_unbounded D L hc E (r:=r)) x n

theorem reserveReadyBottomBody_bijective {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) :
    Injective (reserveReadyBottomBody D L hc E (r:=r) x) ∧
      range (reserveReadyBottomBody D L hc E (r:=r) x) =
        {b | LegalNumberedWordBody D L hc (E.read r) x b} := by
  let active := ordinaryBottomCode D L hc E (r:=r)
  let ub := ordinaryBottomCode_unbounded D L hc E (r:=r)
  let e := fixedNumberedWordBodies Unit
  constructor
  · intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (congrArg (fun q : NumberedWordBody Unit => q.2.1) hij)
      | inr j =>
        exact ((reserveReadyBottomBody_ordinary D L hc E (r:=r) x j).2
          (congrArg (fun q : NumberedWordBody Unit => q.2.2) hij.symm)).elim
    | inr i =>
      cases j with
      | inl j =>
        exact ((reserveReadyBottomBody_ordinary D L hc E (r:=r) x i).2
          (congrArg (fun q : NumberedWordBody Unit => q.2.2) hij)).elim
      | inr j =>
        exact congrArg Sum.inr ((activeRosterIndex_strictMono active ub x).injective (e.injective hij))
  · ext b
    constructor
    · rintro ⟨i,rfl⟩
      cases i with
      | inl m => simp [reserveReadyBottomBody,LegalNumberedWordBody]
      | inr n => exact (reserveReadyBottomBody_ordinary D L hc E (r:=r) x n).1
    · intro hb
      by_cases h : b.2.2 = []
      · exact ⟨Sum.inl b.2.1,Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl h.symm)⟩
      · have hb' : LegalNumberedWordBody D L hc (E.read r) x b := hb
        have hA : active x (e.symm b) := by
          change LegalNumberedWordBody D L hc (E.read r) x (e (e.symm b)) ∧
            (e (e.symm b)).2.2 ≠ []
          simpa only [Equiv.apply_symm_apply] using And.intro hb' h
        have he : e.symm b ∈ range (activeRosterIndex active ub x) := by
          rw [activeRosterIndex_enumerates]
          exact hA
        obtain ⟨j,hj⟩ := he
        exact ⟨Sum.inr j,(congrArg e hj).trans (e.apply_symm_apply _)⟩

theorem reserveReadyBottomBody_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (q : ℕ ⊕ ℕ) :
    CountableFieldRead (printedGenericDiagrams D) (fun x => reserveReadyBottomBody D L hc E (r:=r) x q) := by
  cases q with
  | inl m => exact CountableFieldRead.const _ _
  | inr n =>
    let active := ordinaryBottomCode D L hc E (r:=r)
    let ub := ordinaryBottomCode_unbounded D L hc E (r:=r)
    have hRead : CountableFieldRead (printedGenericDiagrams D)
        (fun x => activeRosterIndex active ub x n) := by
      apply CountableFieldRead.of_fixed_on
      · intro i
        apply activeRosterIndex_borel_fibres
        intro j
        let b := fixedNumberedWordBodies Unit j
        change MeasurableSet {x | LegalNumberedWordBody D L hc (E.read r) x b ∧ b.2.2 ≠ []}
        exact (LegalNumberedWordBody_borel D L hc (E.read r) b).inter (MeasurableSet.const _)
      · intro x y
        apply activeRosterIndex_eq_of_same_active active ub _ n
        intro j
        simp only [active,ordinaryBottomCode,LegalNumberedWordBody,
          firstAlphabetOccurrence_constant_on_generic D L hc (E.read r) x.1 y.1 x.2 y.2]
    exact hRead.map (fixedNumberedWordBodies Unit)

def legalBottomIndexEquiv {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) {I : Type v} (f : I → NumberedWordBody Unit)
    (hI : Injective f) (hRange : range f = {b | LegalNumberedWordBody D L hc (E.read r) x b}) :
    I ≃ {b : NumberedWordBody Unit // LegalNumberedWordBody D L hc (E.read r) x b} :=
  Equiv.ofBijective (fun i => ⟨f i, show f i ∈ {b | LegalNumberedWordBody D L hc (E.read r) x b} from
      hRange ▸ mem_range_self i⟩)
    ⟨fun _ _ e => hI (congrArg Subtype.val e),fun b => by
      obtain ⟨i,hi⟩ := (hRange.symm ▸ b.2 : b.1 ∈ range f)
      exact ⟨i,Subtype.ext hi⟩⟩

def reserveReadyBottomIndexEquiv {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D) (x : Diagram D) :
    ℕ ≃ ℕ ⊕ ℕ :=
  (legalBottomIndexEquiv D L hc E x (printedWordBodyRoster D L hc (E.read r) Unit x)
    (printedWordBodyRoster_bijective D L hc (E.read r) Unit x).1
    (printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2).trans
  (legalBottomIndexEquiv D L hc E x (reserveReadyBottomBody D L hc E (r:=r) x)
    (reserveReadyBottomBody_bijective D L hc E (r:=r) x).1
    (reserveReadyBottomBody_bijective D L hc E (r:=r) x).2).symm

theorem reserveReadyBottomIndexEquiv_iff {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (i : ℕ) (j : ℕ ⊕ ℕ) :
    reserveReadyBottomIndexEquiv D L hc E (r:=r) x i = j ↔
      printedWordBodyRoster D L hc (E.read r) Unit x i = reserveReadyBottomBody D L hc E (r:=r) x j := by
  unfold reserveReadyBottomIndexEquiv
  rw [Equiv.trans_apply,Equiv.symm_apply_eq]
  exact Subtype.ext_iff

theorem reserveReadyBottomIndexEquiv_read {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Iio a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (i : ℕ) : CountableFieldRead (printedGenericDiagrams D)
      (fun x => reserveReadyBottomIndexEquiv D L hc E (r:=r) x i) := by
  let G := printedGenericDiagrams D
  have hOld : CountableFieldRead G (fun x => printedWordBodyRoster D L hc (E.read r) Unit x i) :=
    CountableFieldRead.of_fixed_on _ (printedWordBodyRoster_borel_fibres D L hc (E.read r) Unit i)
      (fun x y => printedWordBodyRoster_constant_on_generic D L hc (E.read r) Unit x.2 y.2 i)
  have h (j : ℕ ⊕ ℕ) : CountableFieldRead G (fun x =>
      decide (printedWordBodyRoster D L hc (E.read r) Unit x i =
        reserveReadyBottomBody D L hc E (r:=r) x j)) :=
    (hOld.pair (reserveReadyBottomBody_read D L hc E (r:=r) j)).map
      (fun p => decide (p.1 = p.2))
  constructor
  · intro j
    convert (h j).b true using 1
    ext x
    simp only [mem_ofPred_eq,decide_eq_true_eq,reserveReadyBottomIndexEquiv_iff]
  · intro j
    convert (h j).c true using 1
    ext x
    simp only [mem_ofPred_eq,decide_eq_true_eq,reserveReadyBottomIndexEquiv_iff]
    rfl

end
end InvariantsUniversality.Chapter4.Interval

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem reserveRung_nonzero {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1) (n : ℕ) :
    (scheduleLadder L r hr n).1.1 ≠ 0 := by
  obtain ⟨s,h⟩ := S.successors r hr n
  change s+1 = (scheduleLadder L r hr n).1.1 at h
  rw [←h,←Order.succ_eq_add_one]
  exact ne_of_gt (zero_le.trans_lt (Order.lt_succ s))

theorem reserveParent_nonzero {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (p : ParentSpec r)
    (h : parentSpec ((printedDiagramSpec S).shape r) = some p) :
    r.1 ≠ 0 ∧ p.rank.1.1 ≠ 0 := by
  rw [(printedDiagramAddressData S).nodeParent] at h
  change (scheduleNode S r).parent = _ at h
  by_cases ho : Nonempty (Occurrence L r)
  · obtain ⟨⟨s,hs,n,hn⟩⟩ := ho
    have e : (scheduleLadder L s hs n).1 = r := Subtype.ext hn
    subst r
    cases n with
    | zero => rw [scheduleNode_limitZero S s hs] at h; cases h
    | succ n =>
      obtain ⟨hlt,hp⟩ := scheduleNode_limitLater S s hs n
      rw [hp] at h
      let pp : ParentSpec (scheduleLadder L s hs (n+1)).1 :=
        ⟨⟨(scheduleLadder L s hs n).1,hlt⟩,fun i =>
          S.words s n (Fin.init ((S.words s (n+1)).symm i))⟩
      change some pp = some p at h
      have he : pp = p := Option.some.inj h
      rw [←he]
      exact ⟨reserveRung_nonzero S s hs (n+1),reserveRung_nonzero S s hs n⟩
  · have e : scheduleNode S r = .plain := dite_eq_right ho
    rw [e] at h
    cases h

/-- Moving only the bottom slots leaves all actual scheduled tree
parents and path digits untouched. The existing raw reindexing then
moves precisely the incidence columns over the bottom as required. -/
def printedBottomOnlyReindexing {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (q : Rank a → ℕ ≃ ℕ) : RawReindexing (printedDiagramSpec S) where
  perm r := if r.1 = 0 then q r else Equiv.refl _
  paths _ _ _ _ _ := Homeomorph.refl _
  parent := by
    intro r p h i
    obtain ⟨hr,hp⟩ := reserveParent_nonzero S r p h
    simp only [ite_eq_right hr,ite_eq_right hp,Equiv.refl_apply]
  path := by
    intro r hr ladder code shape x n
    have he : Shape.limit hr (scheduleLadder L r hr) (S.words r) = Shape.limit hr ladder code :=
      (scheduleShape_limit S r hr).symm.trans shape
    cases he
    simp only [ite_eq_right (reserveRung_nonzero S r hr n),Equiv.refl_apply,Homeomorph.refl_apply,id_eq]

def actualReserveReadyReindexing {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (x : Diagram (printedDiagramSpec S)) :
    RawReindexing (printedDiagramSpec S) :=
  printedBottomOnlyReindexing S (fun r =>
    (reserveReadyBottomIndexEquiv (printedDiagramSpec S) L hc E (r:=r) x).trans
      Equiv.natSumNatEquivNat)

theorem actualReserveReadyReindexing_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (x : Diagram (printedDiagramSpec S))
    (r : Rank a) (hr : r.1 = 0) (i : ℕ) (j : ℕ ⊕ ℕ) :
    (actualReserveReadyReindexing S hc E x).perm r i = Equiv.natSumNatEquivNat j ↔
      printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i =
        reserveReadyBottomBody (printedDiagramSpec S) L hc E (r:=r) x j := by
  unfold actualReserveReadyReindexing printedBottomOnlyReindexing
  simp only [hr,ite_true,Equiv.trans_apply,Equiv.apply_eq_iff_eq]
  exact reserveReadyBottomIndexEquiv_iff (printedDiagramSpec S) L hc E x i j

theorem actualReserveReadyReindexing_other {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (x : Diagram (printedDiagramSpec S))
    (r : Rank a) (hr : r.1 ≠ 0) :
    (actualReserveReadyReindexing S hc E x).perm r = Equiv.refl _ := by
  unfold actualReserveReadyReindexing printedBottomOnlyReindexing
  simp only [ite_eq_right hr]

theorem actualReserveReadyReindexing_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (i : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x => (actualReserveReadyReindexing S hc E x).perm r i) := by
  by_cases hr : r.1 = 0
  · unfold actualReserveReadyReindexing printedBottomOnlyReindexing
    simp only [hr,ite_true,Equiv.trans_apply]
    exact (reserveReadyBottomIndexEquiv_read (printedDiagramSpec S) L hc E (r:=r) i).map
      Equiv.natSumNatEquivNat
  · simp only [actualReserveReadyReindexing_other S hc E _ r hr,Equiv.refl_apply]
    exact CountableFieldRead.const _ i

theorem actualReserveReadyReindexing_inverseRead {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Iio a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (r : Rank a) (i : ℕ) :
    CountableFieldRead (printedGenericDiagrams (printedDiagramSpec S))
      (fun x => ((actualReserveReadyReindexing S hc E x).perm r).symm i) := by
  constructor
  · intro j
    convert (actualReserveReadyReindexing_read S hc E r j).b i using 1
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro he
      simpa only [Equiv.apply_symm_apply] using
        (congrArg ((actualReserveReadyReindexing S hc E x).perm r) he).symm
    · intro he
      simpa only [Equiv.symm_apply_apply] using
        (congrArg ((actualReserveReadyReindexing S hc E x).perm r).symm he).symm
  · intro j
    convert (actualReserveReadyReindexing_read S hc E r j).c i using 1
    ext x
    simp only [mem_ofPred_eq]
    constructor
    · intro he
      simpa only [Equiv.apply_symm_apply] using
        (congrArg ((actualReserveReadyReindexing S hc E x).perm r) he).symm
    · intro he
      simpa only [Equiv.symm_apply_apply] using
        (congrArg ((actualReserveReadyReindexing S hc E x).perm r).symm he).symm

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.reserveReadyBottomBody_bijective
#print axioms InvariantsUniversality.Chapter4.Interval.actualReserveReadyReindexing_iff

namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedConcreteMasterCorpus_base_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry h) (printedConcreteMasterCorpus S hc tag E Q T x r i) =
      printedCorpusBottom S hc E Q r hr h x i := by
  unfold printedConcreteMasterCorpus printedMasterCorpus
  let D := printedDiagramSpec S
  let R := fun k hk => printedDirectCorpusLimitPath S hc tag E k hk
  have cast (c : Shape r) (e : D.shape r=c) :
      Eq.mp (congrArg Shape.Entry e) (printedMasterCorpusEntry S hc E Q T R r (D.shape r) rfl x i) =
        printedMasterCorpusEntry S hc E Q T R r c e x i := by
    cases e
    rfl
  exact cast _ h

theorem printedBottomEntry_cast_unchanged {a : Ordinal.{u}} {D : DiagramSpec a}
    (f : RawReindexing D) (r : Rank a) (hr : r.1=0) (h : D.shape r=.base hr)
    (q : (D.shape r).Entry) :
    Eq.mp (congrArg Shape.Entry h) (f.entry r (D.shape r) rfl q) =
      Eq.mp (congrArg Shape.Entry h) q := by
  have cast (c : Shape r) (e : D.shape r=c) :
      Eq.mp (congrArg Shape.Entry e) (f.entry r (D.shape r) rfl q) =
        f.entry r c e (Eq.mp (congrArg Shape.Entry e) q) := by
    cases e
    rfl
  exact cast _ h

def printedReserveReadyCorpus {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (x : Diagram (printedDiagramSpec S)) : Diagram (printedDiagramSpec S) :=
  (actualReserveReadyReindexing S hc E x).map (printedConcreteMasterCorpus S hc tag E Q T x)

theorem printedReserveReadyCorpus_base_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x : Diagram (printedDiagramSpec S)) (j : ℕ ⊕ ℕ) :
    Eq.mp (congrArg Shape.Entry h)
      (printedReserveReadyCorpus S hc tag E Q T x r (Equiv.natSumNatEquivNat j)) =
      printedBottomBodyReal S E Q r hr h x
        (reserveReadyBottomBody (printedDiagramSpec S) L hc (r:=r) E x j) := by
  let i := ((actualReserveReadyReindexing S hc E x).perm r).symm (Equiv.natSumNatEquivNat j)
  have e := (actualReserveReadyReindexing_iff S hc E x r hr i j).mp
    (Equiv.apply_symm_apply _ _)
  unfold printedReserveReadyCorpus RawReindexing.map
  rw [printedBottomEntry_cast_unchanged _ r hr h,printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h]
  change printedBottomBodyReal S E Q r hr h x _ = _
  rw [e]

theorem printedReserveReadyCorpus_reserved_value {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x : Diagram (printedDiagramSpec S)) (m : ℕ) :
    Eq.mp (congrArg Shape.Entry h)
      (printedReserveReadyCorpus S hc tag E Q T x r (Equiv.natSumNatEquivNat (.inl m))) =
        Q.encode m 0 (fun i=>Fin.elim0 i) := by
  rw [printedReserveReadyCorpus_base_read S hc tag E Q T r hr h]
  unfold reserveReadyBottomBody printedBottomBodyReal
  congr 1
  funext i
  exact Fin.elim0 i

theorem printedReserveReadyCorpus_ordinary_ne_reserved {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) (n m : ℕ) :
    Eq.mp (congrArg Shape.Entry h)
      (printedReserveReadyCorpus S hc tag E Q T x r (Equiv.natSumNatEquivNat (.inr n))) ≠
    Eq.mp (congrArg Shape.Entry h)
      (printedReserveReadyCorpus S hc tag E Q T y r (Equiv.natSumNatEquivNat (.inl m))) := by
  rw [printedReserveReadyCorpus_base_read S hc tag E Q T r hr h,
      printedReserveReadyCorpus_base_read S hc tag E Q T r hr h]
  intro he
  obtain ⟨_,hh⟩ := (printedBottomBodyReal_complete S E Q r hr h x y _ _).mp he
  have hn := hh.length_eq
  simp only [reserveReadyBottomBody,List.length_map,List.length_nil] at hn
  exact (reserveReadyBottomBody_ordinary (printedDiagramSpec S) L hc (r:=r) E x n).2
    (List.length_eq_zero_iff.mp hn)

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedReserveReadyCorpus_reserved_value
#print axioms InvariantsUniversality.Chapter4.Interval.printedReserveReadyCorpus_ordinary_ne_reserved
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedFirstNameIndex_represents {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (p : PrintedAlphabetName D r) :
    let i := printedFirstNameIndex D L hc E x p
    firstAlphabetOccurrence D L hc (E.read r) x i=i ∧ AlphabetNameEq D x x (E.read r i) p := by
  let i := surjInv (E.onto r) p
  have hi : E.read r i=p := rightInverse_surjInv (E.onto r) p
  change firstAlphabetOccurrence D L hc (E.read r) x
      (firstAlphabetOccurrence D L hc (E.read r) x i)
    = firstAlphabetOccurrence D L hc (E.read r) x i ∧
    AlphabetNameEq D x x (E.read r (firstAlphabetOccurrence D L hc (E.read r) x i)) p
  exact ⟨firstAlphabetOccurrence_idempotent D L hc (E.read r) x i,
    hi ▸ firstAlphabetOccurrence_spec D L hc (E.read r) x i⟩

theorem printedRosterWord_counterpart {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x y : Diagram D) (w : List ℕ)
    (h : ∀ i ∈ w, ∃ p, AlphabetNameEq D x y (E.read r i) p) :
    ∃ v : List ℕ, (∀ j ∈ v, firstAlphabetOccurrence D L hc (E.read r) y j=j) ∧
      List.Forall₂ (AlphabetNameEq D x y) (w.map (E.read r)) (v.map (E.read r)) := by
  induction w with
  | nil => exact ⟨[],by simp,.nil⟩
  | cons i w ih =>
    obtain ⟨p,hp⟩ := h i (List.mem_cons_self)
    obtain ⟨v,hv,hm⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    let j := printedFirstNameIndex D L hc E y p
    obtain ⟨hfix,hRep⟩ := printedFirstNameIndex_represents D L hc E y p
    refine ⟨j::v,?_ ,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl|hk
      · exact hfix
      · exact hv k hk
    · exact .cons (alphabetNameEq_trans D L hc hp (alphabetNameEq_symm D L hc hRep)) hm

/-- The canonical first-occurrence enumeration does not prevent a
finite record whose letters have counterparts from being represented
in the other input, regardless of repeated raw ranks. -/
theorem printedWordBodyRoster_counterpart {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (P : Type*) [Countable P] [Nonempty P]
    (x y : Diagram D) (b : NumberedWordBody P)
    (h : ∀ i ∈ b.2.2, ∃ p, AlphabetNameEq D x y (E.read r i) p) :
    ∃ j, let c := printedWordBodyRoster D L hc (E.read r) P y j
      c.1=b.1 ∧ c.2.1=b.2.1 ∧
      List.Forall₂ (AlphabetNameEq D x y) (b.2.2.map (E.read r)) (c.2.2.map (E.read r)) := by
  obtain ⟨v,hv,hE⟩ := printedRosterWord_counterpart D L hc E x y b.2.2 h
  let F := printedWordBodyRoster D L hc (E.read r) P y
  have hr : (b.1,b.2.1,v) ∈ range F := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) P y).2]
    exact hv
  obtain ⟨j,hj⟩ := hr
  refine ⟨j,?_⟩
  change (F j).1=b.1 ∧ (F j).2.1=b.2.1 ∧
    List.Forall₂ (AlphabetNameEq D x y) (b.2.2.map (E.read r)) ((F j).2.2.map (E.read r))
  rw [hj]
  exact ⟨rfl,rfl,hE⟩

/-- For an entire common bottom roster, the generated physical
rosters coincide. Conversely, unequal input bottom rosters are
detected by a one-letter word on the deficient side. -/
theorem printedCorpusBottom_range_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) :
    range (printedCorpusBottom S hc E Q r hr h x) =
      range (printedCorpusBottom S hc E Q r hr h y) ↔ rosterEq (printedDiagramSpec S) x y r := by
  let D := printedDiagramSpec S
  have hP : Prefix D r.1 x y := by
    intro b hb
    exact (not_lt_zero (hr ▸ hb)).elim
  have hC := printedBothNameCounterparts_before_or_at D L hc hP
  have compare : ∀ (x' y' : Diagram D), (∀ p : PrintedAlphabetName D r, ∃ q, AlphabetNameEq D x' y' p q) →
      range (printedCorpusBottom S hc E Q r hr h x') ⊆
        range (printedCorpusBottom S hc E Q r hr h y') := by
    intro x' y' hC
    rintro _ ⟨i,rfl⟩
    let b := printedWordBodyRoster D L hc (E.read r) Unit x' i
    obtain ⟨j,_,hm,hW⟩ := printedWordBodyRoster_counterpart D L hc E Unit x' y' b
      (fun i _=>hC (E.read r i))
    exact ⟨j, ((printedBottomBodyReal_complete S E Q r hr h x' y' _ _).mpr ⟨hm.symm,hW⟩).symm⟩
  have recover : ∀ (x' y' : Diagram D),
      range (printedCorpusBottom S hc E Q r hr h x') ⊆
        range (printedCorpusBottom S hc E Q r hr h y') →
      ∀ p : PrintedAlphabetName D r, ∃ q, AlphabetNameEq D x' y' p q := by
    intro x' y' hInc p
    let i := printedFirstNameIndex D L hc E x' p
    obtain ⟨hi,hN⟩ := printedFirstNameIndex_represents D L hc E x' p
    let b : NumberedWordBody Unit := ((),0,[i])
    let f := printedWordBodyRoster D L hc (E.read r) Unit x'
    have hb : b∈range f := by
      rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x').2]
      simpa [b,LegalNumberedWordBody] using hi
    obtain ⟨n,hn⟩ := hb
    obtain ⟨j,hj⟩ : printedCorpusBottom S hc E Q r hr h x' n ∈ _ :=
      hInc (mem_range_self n)
    obtain ⟨_,hW⟩ := (printedBottomBodyReal_complete S E Q r hr h x' y' _ _).mp hj.symm
    change List.Forall₂ (AlphabetNameEq D x' y') ((f n).2.2.map (E.read r)) _ at hW
    rw [hn] at hW
    have h' : ∃ q, AlphabetNameEq D x' y' (E.read r i) q := by
      have hh : 0 < (b.2.2.map (E.read r)).length := by simp [b]
      have hk := hW.length_eq ▸ hh
      have e := hW.get hh hk
      exact ⟨_,by simpa [b] using e⟩
    obtain ⟨q,hq⟩ := h'
    exact ⟨q,alphabetNameEq_trans D L hc (alphabetNameEq_symm D L hc hN) hq⟩
  constructor
  · intro he
    exact hC.mp ⟨recover x y he.le,fun q => by
      obtain ⟨p,hp⟩ := recover y x he.ge q
      exact ⟨p,alphabetNameEq_symm D L hc hp⟩⟩
  · intro he
    obtain ⟨hx,hy⟩ := hC.mpr he
    exact Subset.antisymm (compare x y hx) (compare y x (fun q=>by
      obtain ⟨p,hp⟩ := hy q
      exact ⟨p,alphabetNameEq_symm D L hc hp⟩))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedCorpusBottom_range_iff
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The child number used by the corpus catalogue is exactly the
last digit of the actual prefix-node index on the scheduled ladder. -/
theorem printedRungSlot_prefixRead {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1)
    (path : ℕ→ℕ) (n : ℕ) :
    (printedDiagramAddressData S).atlas.slot (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) path)=path n := by
  change (scheduleNode S (scheduleLadder L r hr n).1).slot (prefixRead n (S.words r n) path) = path n
  cases n with
  | zero =>
    rw [scheduleNode_limitZero S r hr]
    simp only [NodeChart.slot,prefixRead,Equiv.symm_apply_apply,Fin.val_last]
  | succ n =>
    obtain ⟨hn,e⟩ := scheduleNode_limitLater S r hr n
    rw [e]
    simp only [NodeChart.slot,prefixRead,Equiv.symm_apply_apply,Fin.val_last]

theorem printedConcreteMasterCorpus_limit_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1) (x : Diagram (printedDiagramSpec S)) (i : ℕ) :
    Eq.mp (congrArg Shape.Entry (scheduleShape_limit S r hr))
      (printedConcreteMasterCorpus S hc tag E Q T x r i) =
      printedDirectCorpusLimitPath S hc tag E r hr x i := by
  unfold printedConcreteMasterCorpus printedMasterCorpus
  let D := printedDiagramSpec S
  let R := fun k hk => printedDirectCorpusLimitPath S hc tag E k hk
  have cast (c : Shape r) (e : D.shape r=c) :
      Eq.mp (congrArg Shape.Entry e) (printedMasterCorpusEntry S hc E Q T R r (D.shape r) rfl x i) =
        printedMasterCorpusEntry S hc E Q T R r c e x i := by
    cases e
    rfl
  exact cast _ (scheduleShape_limit S r hr)

theorem printedConcreteMasterCorpus_limit_vertexEq_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1) (x y : Diagram (printedDiagramSpec S)) (i j : ℕ) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    let a := printedDirectCorpusLimitPath S hc tag E r hr x i
    let b := printedDirectCorpusLimitPath S hc tag E r hr y j
    vertexEq D (C x) (C y) r i j ↔ ∀ n,
      vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
        (prefixRead n (S.words r n) a) (prefixRead n (S.words r n) b) := by
  dsimp only
  rw [vertexEq_shapeCast _ _ _ _ _ (scheduleShape_limit S r hr),
    printedConcreteMasterCorpus_limit_read S hc tag E Q T r hr x i,
    printedConcreteMasterCorpus_limit_read S hc tag E Q T r hr y j]
  rfl

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_limit_vertexEq_iff
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedRawDigit {a : Ordinal.{u}} {r : Rank a} (c : Shape r)
    (entry : c.Entry) (n m : ℕ) : Bool :=
  match c with
  | .base _ => entry n
  | .successor .. => entry n
  | .limit .. => decide (entry n=m)

theorem printedRawDigit_continuous {a : Ordinal.{u}} {r : Rank a} (c : Shape r) (n m : ℕ) :
    Continuous (fun (entry : c.Entry) => printedRawDigit c entry n m) := by
  cases c with
  | base => exact continuous_apply n
  | successor => exact continuous_apply n
  | limit =>
    exact (continuous_of_discreteTopology (f:=fun t : ℕ=>decide (t=m))).comp (continuous_apply n)

theorem printedRawDigit_injective {a : Ordinal.{u}} {r : Rank a} (c : Shape r) :
    Injective (fun (entry : c.Entry) n m => printedRawDigit c entry n m) := by
  intro p q h
  cases c with
  | base => exact funext (fun n=>congrFun (congrFun h n) 0)
  | successor => exact funext (fun n=>congrFun (congrFun h n) 0)
  | limit =>
    funext n
    have hn := congrFun (congrFun h n) (p n)
    simpa [printedRawDigit,eq_comm] using hn.symm

abbrev PrintedRawBitSite {a : Ordinal.{u}} := (Rank a × ℕ × ℕ × ℕ) ⊕ ℕ

/-- All raw diagram coordinates, including repeated and empty rows,
and the extra Cantor parameter, are retained by one continuous code. -/
theorem printedRawDiagramCantorCode {a : Ordinal.{u}} (D : DiagramSpec a)
    (hc : Countable (Rank a)) :
    ∃ c : Diagram D × PrintedCantor→PrintedCantor, Continuous c ∧ Injective c := by
  haveI : Countable (Rank a) := hc
  obtain ⟨g,hg⟩ := Countable.exists_injective_nat (α:=PrintedRawBitSite (a:=a))
  let f (p : Diagram D × PrintedCantor) (u : PrintedRawBitSite (a:=a)) : Bool :=
    match u with
    | .inl (r,k,n,m) => printedRawDigit (D.shape r) (p.1 r k) n m
    | .inr n => p.2 n
  let c (p : Diagram D × PrintedCantor) (i : ℕ) : Bool :=
    if hi : i∈range g then f p (Classical.choose hi) else false
  have hcEval (p : Diagram D × PrintedCantor) (u : PrintedRawBitSite (a:=a)) :
      c p (g u)=f p u := by
    unfold c
    rw [dif_pos (mem_range_self u)]
    exact congrArg (f p) (hg (Classical.choose_spec (mem_range_self u)))
  refine ⟨c,continuous_pi (fun i=>?_ ),fun p q hEq => ?_⟩
  · by_cases hi : i∈range g
    · unfold c
      simp only [dif_pos hi]
      cases (Classical.choose hi) with
      | inl r =>
        obtain ⟨r,k,n,m⟩ := r
        exact (printedRawDigit_continuous (D.shape r) n m).comp
          ((continuous_apply k).comp ((continuous_apply r).comp continuous_fst))
      | inr n => exact (continuous_apply n).comp continuous_snd
    · unfold c
      simp only [dif_neg hi]
      exact continuous_const
  · apply Prod.ext
    · funext r k
      apply printedRawDigit_injective (D.shape r)
      funext n m
      let site : PrintedRawBitSite (a:=a) := .inl (r,k,n,m)
      exact (hcEval p site).symm.trans ((congrFun hEq (g site)).trans (hcEval q site))
    · funext n
      let site : PrintedRawBitSite (a:=a) := .inr n
      exact (hcEval p site).symm.trans ((congrFun hEq (g site)).trans (hcEval q site))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRawDiagramCantorCode
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedTruncateVector (n : ℕ) (w : PrintedLetterVector) : PrintedLetterVector :=
  w.map (fun p=>(p.1,p.2.take n))

theorem printedSuccessorWordProfile_truncate {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (x : Diagram D)
    (w : List (PrintedAlphabetName D r)) (U V : List (PrintedAlphabetName D s)) :
    printedTruncateVector U.length (printedSuccessorWordProfile D r s hs hlt pa h x w (U++V)) =
      printedSuccessorWordProfile D r s hs hlt pa h x w U := by
  unfold printedTruncateVector printedSuccessorWordProfile
  rw [List.map_map,List.map_inj_left]
  intro p _
  simp [List.take_append]

theorem printedSemanticKeyPositions_truncate {a : Ordinal.{u}} (D : DiagramSpec a)
    {s : Rank a} (x : Diagram D) (key : PrintedAlphabetName D s)
    (U V : List (PrintedAlphabetName D s)) :
    ((printedSemanticKeyPositions D x key (U++V)).filter (fun n=>decide (n<U.length))) =
      printedSemanticKeyPositions D x key U := by
  unfold printedSemanticKeyPositions
  suffices H : ∀ (n : ℕ), (((((U++V).zipIdx n).filter
      (fun t=>decide (AlphabetNameEq D x x key t.1))).map Prod.snd).filter
      (fun j=>decide (j<n+U.length))) =
      ((U.zipIdx n).filter (fun t=>decide (AlphabetNameEq D x x key t.1))).map Prod.snd by
    simpa only [Nat.zero_add] using H 0
  have hV : ∀ k : ℕ, ((((V.zipIdx k).filter
      (fun t=>decide (AlphabetNameEq D x x key t.1))).map Prod.snd).filter
      (fun j=>decide (j<k))) = [] := by
    intro k
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    have hu := List.mem_of_mem_filter hp
    have hb : k≤p.2 := by
      clear hp hj
      induction V generalizing k with
      | nil => simp at hu
      | cons v vs ih =>
        rw [List.zipIdx_cons] at hu
        cases List.mem_cons.mp hu with
        | inl he => simp [he]
        | inr hu => exact (Nat.le_succ k).trans (ih (k+1) hu)
    simp [not_lt_of_ge hb]
  intro n
  rw [List.zipIdx_append,List.filter_append,List.map_append,List.filter_append,hV,List.append_nil]
  have HH : ∀ (U : List (PrintedAlphabetName D s)) (m : ℕ),
      ∀ p ∈ U.zipIdx m, p.2 < m+U.length := by
    intro W
    induction W with
    | nil => simp
    | cons v vs ih =>
      intro m p hp
      rw [List.zipIdx_cons,List.mem_cons] at hp
      cases hp with
      | inl he => rw [he,List.length_cons]; omega
      | inr hp =>
        have he := ih (m+1) p hp
        simp only [List.length_cons]
        omega
  rw [List.filter_eq_self]
  intro j hj
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
  simp [HH U n p (List.mem_of_mem_filter hp)]

def printedTruncateRestriction (n : ℕ) (B : PrintedRestrictionCode) : PrintedRestrictionCode :=
  let cut := fun t : List ℕ × ℕ × PrintedLetterVector =>
    ((t.1.filter (fun j=>decide (j<n))),t.2.1,printedTruncateVector n t.2.2)
  (B.1,B.2.1,printedTruncateVector n B.2.2.1,printedTruncateVector n B.2.2.2.1,
    (B.2.2.2.2.map cut).filter (fun t=> !t.1.isEmpty))

/-- Any appended tests, including the dummy used to avoid reserved
bottom payloads, preserve all distinctions already paid for by the
finite prefix. Whole retained-key positions are truncated as well. -/
theorem printedRestriction_truncate {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (x : Diagram D)
    (B : PrintedLiteralSuccessorFields D r s) (U V : List (PrintedAlphabetName D s)) :
    printedTruncateRestriction U.length (printedLiteralRestriction D r s hs hlt pa h x B (U++V)) =
      printedLiteralRestriction D r s hs hlt pa h x B U := by
  let W := fun U w => printedSuccessorWordProfile D r s hs hlt pa h x w U
  let tr := fun U (t : PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r)) =>
    (printedSemanticKeyPositions D x t.1 U,t.2.1,W U t.2.2)
  let cut := fun t : List ℕ × ℕ × PrintedLetterVector =>
    (t.1.filter (fun j=>decide (j<U.length)),t.2.1,printedTruncateVector U.length t.2.2)
  let keep := fun t : List ℕ × ℕ × PrintedLetterVector => !t.1.isEmpty
  have hCut (t : PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r)) : cut (tr (U++V) t)=tr U t := by
    apply Prod.ext (printedSemanticKeyPositions_truncate D x t.1 U V)
    exact Prod.ext rfl (printedSuccessorWordProfile_truncate D r s hs hlt pa h x t.2.2 U V)
  have hFilter (Q : List (PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r))) :
      ((((Q.map (tr (U++V))).filter keep).map cut).filter keep) = (Q.map (tr U)).filter keep := by
    induction Q with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons]
      by_cases hK : keep (tr (U++V) t) = true
      · simp only [List.filter_cons_of_pos,hK,List.map_cons,hCut]
        by_cases h₀ : keep (tr U t) = true <;> simp [List.filter_cons,h₀,ih]
      · have hN : keep (tr U t) = false := by
          have he : (tr (U++V) t).1=[] := by
            simpa [keep,List.isEmpty_iff] using hK
          have h0 := congrArg Prod.fst (hCut t)
          change ((tr (U++V) t).1.filter (fun j=>decide (j<U.length))) = (tr U t).1 at h0
          rw [he,List.filter_nil] at h0
          simp [keep,h0.symm]
        simp [List.filter_cons,hK,hN,ih]
  unfold printedTruncateRestriction printedLiteralRestriction
  change (B.1,B.2.1,printedTruncateVector U.length (W (U++V) B.2.2.1),
    printedTruncateVector U.length (W (U++V) B.2.2.2.1),
    ((((B.2.2.2.2.map (tr (U++V))).filter keep).map cut).filter keep)) =
      (B.1,B.2.1,W U B.2.2.1,W U B.2.2.2.1,(B.2.2.2.2.map (tr U)).filter keep)
  simp only [W,printedSuccessorWordProfile_truncate,hFilter]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRestriction_truncate
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedForall₂_split {α β : Type*} {R : α→β→Prop}
    (a b : List α) (c d : List β) (hlen : a.length=c.length)
    (h : List.Forall₂ R (a++b) (c++d)) :
    List.Forall₂ R a c ∧ List.Forall₂ R b d := by
  induction a generalizing c with
  | nil =>
    have e : c=[] := List.length_eq_zero_iff.mp hlen.symm
    subst c
    exact ⟨.nil,h⟩
  | cons x xs ih =>
    cases c with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.cons_append] at h
      cases h with
      | cons hxy hRest =>
        obtain ⟨h₁,h₂⟩ := ih ys (Nat.succ.inj hlen) hRest
        exact ⟨.cons hxy h₁,h₂⟩

theorem printedForall₂_equalBlocks {α β γ δ : Type*} (R : γ→δ→Prop)
    {k : ℕ} (hk : k≠0)
    (a : α→List γ) (b : β→List δ) (ha : ∀ x, (a x).length=k)
    (hb : ∀ y, (b y).length=k) (U : List α) (V : List β)
    (h : List.Forall₂ R (U.flatMap a) (V.flatMap b)) :
    List.Forall₂ (fun x y=>List.Forall₂ R (a x) (b y)) U V := by
  induction U generalizing V with
  | nil =>
    cases V with
    | nil => exact .nil
    | cons y ys =>
      have e := h.length_eq
      simp [hb] at e
      omega
  | cons x xs ih =>
    cases V with
    | nil =>
      have e := h.length_eq
      simp [ha] at e
      omega
    | cons y ys =>
      simp only [List.flatMap_cons] at h
      obtain ⟨h₁,h₂⟩ := printedForall₂_split _ _ _ _ ((ha x).trans (hb y).symm) h
      exact .cons h₁ (ih _ h₂)

theorem printedFirstNameIndex_between {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x y : Diagram D) (p q : PrintedAlphabetName D r) :
    AlphabetNameEq D x y
      (E.read r (printedFirstNameIndex D L hc E x p))
      (E.read r (printedFirstNameIndex D L hc E y q)) ↔ AlphabetNameEq D x y p q := by
  have hp := (printedFirstNameIndex_represents D L hc E x p).2
  have hq := (printedFirstNameIndex_represents D L hc E y q).2
  exact ⟨fun he => alphabetNameEq_trans D L hc (alphabetNameEq_symm D L hc hp)
    (alphabetNameEq_trans D L hc he hq),
    fun he => alphabetNameEq_trans D L hc hp (alphabetNameEq_trans D L hc he
      (alphabetNameEq_symm D L hc hq))⟩

theorem printedDirectLimitWords_between {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (n j : ℕ) (hj : j≤n)
    (u v : List ℕ) (h :
      let t := (scheduleLadder L r hr n).1
      List.Forall₂ (fun i k=>AlphabetNameEq (printedDiagramSpec S) x y (E.read t i) (E.read t k))
        (printedDirectLimitWordNumbers S hc E r hr u n x) (printedDirectLimitWordNumbers S hc E r hr v n y)) :
    List.Forall₂ (fun i k=>AlphabetNameEq (printedDiagramSpec S) x y
      (printedDirectLimitCoordinate S hc r hr j (E.read r i) x)
      (printedDirectLimitCoordinate S hc r hr j (E.read r k) y)) u v := by
  let D := printedDiagramSpec S
  let s := (scheduleLadder L r hr j).1
  let t := (scheduleLadder L r hr n).1
  let R := fun i k => AlphabetNameEq D x y (E.read t i) (E.read t k)
  let f := printedDirectLimitWordBlock S hc E r hr x n
  let g := printedDirectLimitWordBlock S hc E r hr y n
  have hf (i : ℕ) : (f i).length=n+1 := by simp [f,printedDirectLimitWordBlock]
  have hg (k : ℕ) : (g k).length=n+1 := by simp [g,printedDirectLimitWordBlock]
  have hR : List.Forall₂ R (u.flatMap f) (v.flatMap g) := h
  have hB := printedForall₂_equalBlocks R (Nat.succ_ne_zero n) f g hf hg u v hR
  clear h hR
  induction hB with
  | nil => exact .nil
  | @cons i k us vs ht _ ih =>
    let p := printedDirectLimitCoordinate S hc r hr j (E.read r i) x
    let q := printedDirectLimitCoordinate S hc r hr j (E.read r k) y
    have he := ht.get (i:=j) (by rw [hf]; exact Nat.lt_succ_of_le hj) (by rw [hg]; exact Nat.lt_succ_of_le hj)
    have he' : AlphabetNameEq D x y
        (E.read t (printedFirstNameIndex D L hc E x (printedNameLift D s p t (printedRungRank_le r hr hj))))
        (E.read t (printedFirstNameIndex D L hc E y (printedNameLift D s q t (printedRungRank_le r hr hj)))) := by
      simpa only [R,f,g,printedDirectLimitWordBlock,List.get_eq_getElem,List.getElem_ofFn] using he
    exact .cons ((printedNameLift_preserves_reflects D x y s t _ p q).mp
      ((printedFirstNameIndex_between D L hc E x y _ _).mp he')) ih

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectLimitWords_between
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedCorpusRungBody {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (n p : ℕ) : NumberedSuccessorBody :=
  let t := (scheduleLadder L r hr n).1
  let s := (actualAddressRung_predecessor S r hr n).1
  successorBodyRoster (printedDiagramSpec S) L hc s t (E.read s) (E.read t) x
    ((printedDiagramAddressData S).atlas.slot t p)

/-- The exact normal form that closes the **forward** limit induction
step from lower successor rigidity. The input hypothesis is solely a
readback from actual *earlier* vertices, never a comparison rule at
the limit being constructed. -/
theorem printedConcreteMasterCorpus_limit_forward {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hLower : let D := printedDiagramSpec S
      let C := printedConcreteMasterCorpus S hc tag E Q T
      ∀ n p q, let t := (scheduleLadder L r hr n).1
        vertexEq D (C x) (C y) t p q →
        let A := printedCorpusRungBody S hc E r hr x n p
        let B := printedCorpusRungBody S hc E r hr y n q
        A.1=B.1 ∧ List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read t l) (E.read t k)) A.2.1 B.2.1)
    (he : vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    let b := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
    let c := printedWordBodyRoster D L hc (E.read r) (List ℕ) y j
    b.1.length=c.1.length ∧ b.2.1=c.2.1 ∧
    List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read r l) (E.read r k)) b.2.2 c.2.2 ∧
    ∀ (n : ℕ) (hn : n < b.1.length) (hn' : n<c.1.length),
      vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
        (prefixRead n (S.words r n) (fun l=>b.1[l]?.getD 0))
        (prefixRead n (S.words r n) (fun l=>c.1[l]?.getD 0)) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let b := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
  let c := printedWordBodyRoster D L hc (E.read r) (List ℕ) y j
  let u := printedDirectCorpusLimitPath S hc tag E r hr x i
  let v := printedDirectCorpusLimitPath S hc tag E r hr y j
  let tags := List.map (fun z=>printedStableLimitTag tag (E.read r z))
  have hE := (printedConcreteMasterCorpus_limit_vertexEq_iff S hc tag E Q T r hr x y i j).mp he
  have hTail (n : ℕ) (hb : b.1.length≤n) (hc' : c.1.length≤n) :
      printedDirectStartNumber b.1.length b.2.1 n (tags b.2.2) =
        printedDirectStartNumber c.1.length c.2.1 n (tags c.2.2) ∧
      (let t := (scheduleLadder L r hr n).1
       List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read t l) (E.read t k))
        (printedDirectLimitWordNumbers S hc E r hr b.2.2 n x)
        (printedDirectLimitWordNumbers S hc E r hr c.2.2 n y)) := by
    have H := hLower n (prefixRead n (S.words r n) u) (prefixRead n (S.words r n) v) (hE n)
    dsimp only at H
    simp only [printedCorpusRungBody,printedRungSlot_prefixRead] at H
    have h1 := printedDirectCorpusLimitPath_afterPrefix S hc tag E r hr x i n hb
    have h2 := printedDirectCorpusLimitPath_afterPrefix S hc tag E r hr y j n hc'
    dsimp only at h1 h2
    rw [h1,h2] at H
    exact H
  have hl : b.1.length=c.1.length := by
    rcases lt_trichotomy b.1.length c.1.length with hlt|hEq|hgt
    · have e := (hTail _ hlt.le le_rfl).1
      simp [printedDirectStartNumber,ne_of_gt hlt] at e
    · exact hEq
    · have e := (hTail _ le_rfl hgt.le).1
      simp [printedDirectStartNumber,ne_of_gt hgt] at e
  have e := (hTail b.1.length le_rfl hl.ge).1
  have e' : printedDirectStartNumber b.1.length b.2.1 b.1.length (tags b.2.2) =
      printedDirectStartNumber b.1.length c.2.1 b.1.length (tags c.2.2) := by
    simpa only [←hl] using e
  obtain ⟨hm,ht⟩ := printedDirectStartNumber_start_inject b.1.length b.2.1 c.2.1 _ _ e'
  have hL : b.2.2.length=c.2.2.length := by
    simpa only [tags,List.length_map] using congrArg List.length ht
  have hWord : List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read r l) (E.read r k)) b.2.2 c.2.2 := by
    refine List.forall₂_iff_get.mpr ⟨hL,fun l hbl hcl => ?_⟩
    let u₀ := b.2.2.get ⟨l,hbl⟩
    let v₀ := c.2.2.get ⟨l,hcl⟩
    have hT : printedStableLimitTag tag (E.read r u₀)=printedStableLimitTag tag (E.read r v₀) := by
      have hTT := List.getElem_of_eq ht (i:=l) (by simpa [tags] using hbl)
      simpa only [tags,u₀,v₀,List.get_eq_getElem,List.getElem_map] using hTT
    apply (printedDirectLimitCoordinate_complete S hc tag r hr x y _ _).mpr
    refine ⟨hT,fun n=>?_⟩
    let N := max n b.1.length
    have H := (hTail N (le_max_right _ _) (hl ▸ le_max_right n b.1.length)).2
    exact (printedDirectLimitWords_between S hc E r hr x y N n (le_max_left _ _) _ _ H).get hbl hcl
  refine ⟨hl,hm,hWord,fun n hn hn' => ?_⟩
  have hprefix (l : Fin (n+1)) :
      b.1[l.1]?.getD 0=u l.1 := by
    have hb : l.1<b.1.length := lt_of_le_of_lt (Nat.le_of_lt_succ l.2) hn
    have he := printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr x i l.1 hb
    change u l.1=b.1[l.1]'hb at he
    rw [he,List.getElem?_eq_getElem hb,Option.getD_some]
  have hprefix' (l : Fin (n+1)) :
      c.1[l.1]?.getD 0=v l.1 := by
    have hc' : l.1<c.1.length := lt_of_le_of_lt (Nat.le_of_lt_succ l.2) hn'
    have he := printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr y j l.1 hc'
    change v l.1=c.1[l.1]'hc' at he
    rw [he,List.getElem?_eq_getElem hc',Option.getD_some]
  have a₀ := congrArg (S.words r n) (funext hprefix)
  have b₀ := congrArg (S.words r n) (funext hprefix')
  change vertexEq D (C x) (C y) (scheduleLadder L r hr n).1 _ _
  change prefixRead n (S.words r n) (fun l=>b.1[l]?.getD 0) = prefixRead n (S.words r n) u at a₀
  change prefixRead n (S.words r n) (fun l=>c.1[l]?.getD 0) = prefixRead n (S.words r n) v at b₀
  rw [a₀,b₀]
  exact hE n

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_limit_forward
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedForall₂_append {α β : Type*} {R : α→β→Prop}
    {a b : List α} {c d : List β}
    (ha : List.Forall₂ R a c) (hb : List.Forall₂ R b d) :
    List.Forall₂ R (a++b) (c++d) := by
  induction ha with
  | nil => exact hb
  | cons he _ ih => exact .cons he ih

theorem printedDirectLimitWords_of_correspond {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (n : ℕ) (u v : List ℕ)
    (h : List.Forall₂ (fun i k=>AlphabetNameEq (printedDiagramSpec S) x y (E.read r i) (E.read r k)) u v) :
    let t := (scheduleLadder L r hr n).1
    List.Forall₂ (fun i k=>AlphabetNameEq (printedDiagramSpec S) x y (E.read t i) (E.read t k))
      (printedDirectLimitWordNumbers S hc E r hr u n x)
      (printedDirectLimitWordNumbers S hc E r hr v n y) := by
  let D := printedDiagramSpec S
  let t := (scheduleLadder L r hr n).1
  let R := fun i k => AlphabetNameEq D x y (E.read t i) (E.read t k)
  let f := printedDirectLimitWordBlock S hc E r hr x n
  let g := printedDirectLimitWordBlock S hc E r hr y n
  change List.Forall₂ R (u.flatMap f) (v.flatMap g)
  induction h with
  | nil => exact .nil
  | @cons i k us vs hk _ ih =>
    simp only [List.flatMap_cons]
    refine printedForall₂_append ?_ ih
    have hf : (f i).length=n+1 := by simp [f,printedDirectLimitWordBlock]
    have hg : (g k).length=n+1 := by simp [g,printedDirectLimitWordBlock]
    refine List.forall₂_iff_get.mpr ⟨hf.trans hg.symm,fun j hj hj' => ?_⟩
    let s := (scheduleLadder L r hr j).1
    let p := printedDirectLimitCoordinate S hc r hr j (E.read r i) x
    let q := printedDirectLimitCoordinate S hc r hr j (E.read r k) y
    have hjn : j≤n := by omega
    have he := (printedNameLift_preserves_reflects D x y s t (printedRungRank_le r hr hjn) p q).mpr
      (((printedDirectLimitCoordinate_complete S hc tag r hr x y _ _).mp hk).2 j)
    have H := (printedFirstNameIndex_between D L hc E x y _ _).mpr he
    simpa only [R,f,g,printedDirectLimitWordBlock,List.get_eq_getElem,List.getElem_ofFn] using H

theorem printedStableLimitTags_of_correspond {a : Ordinal.{u}} (D : DiagramSpec a)
    (tag : Rank a↪ℕ) {x y : Diagram D} {r : Rank a} (p q : PrintedAlphabetName D r)
    (h : AlphabetNameEq D x y p q) :
    printedStableLimitTag tag p=printedStableLimitTag tag q := by
  cases p <;> cases q <;> try simp_all [printedStableLimitTag,AlphabetNameEq,PrintedAlphabetName.code,
    alphabetLeafEq]

theorem printedRawLimitPrefix_agrees
    (p : List ℕ) (path : ℕ→ℕ) {n : ℕ} (hn : n<p.length)
    (h : ∀ l (hl : l<p.length), path l=p[l]'hl)
    (code : (Fin (n+1)→ℕ)≃ℕ) :
    prefixRead n code (fun l=>p[l]?.getD 0)=prefixRead n code path := by
  apply congrArg code
  funext k
  have hk : k.1<p.length := lt_of_le_of_lt (Nat.le_of_lt_succ k.2) hn
  simp only [List.getElem?_eq_getElem hk,Option.getD_some]
  exact (h k.1 hk).symm

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedDirectLimitWords_of_correspond
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- The reverse limit step only asks the earlier successor argument
to compare the actual no-triple continuations, under an already
matched parent. It works with independently enumerated old paths. -/
theorem printedConcreteMasterCorpus_limit_reverse {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hLower : let D := printedDiagramSpec S
      let C := printedConcreteMasterCorpus S hc tag E Q T
      ∀ (n : ℕ) (u v : ℕ→ℕ), let t := (scheduleLadder L r hr n).1
        let p := prefixRead n (S.words r n) u
        let q := prefixRead n (S.words r n) v
        let A := printedCorpusRungBody S hc E r hr x n p
        let B := printedCorpusRungBody S hc E r hr y n q
        (∀ m, n=m+1 → vertexEq D (C x) (C y) (scheduleLadder L r hr m).1
          (prefixRead m (S.words r m) u) (prefixRead m (S.words r m) v)) →
        A.1=B.1 → A.2.2=[] → B.2.2=[] →
        List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read t l) (E.read t k)) A.2.1 B.2.1 →
        vertexEq D (C x) (C y) t p q)
    (hRecord : let D := printedDiagramSpec S
      let C := printedConcreteMasterCorpus S hc tag E Q T
      let b := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
      let c := printedWordBodyRoster D L hc (E.read r) (List ℕ) y j
      b.1.length=c.1.length ∧ b.2.1=c.2.1 ∧
        List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read r l) (E.read r k)) b.2.2 c.2.2 ∧
        ∀ (n : ℕ) (hn : n<b.1.length) (hn' : n<c.1.length),
          vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
            (prefixRead n (S.words r n) (fun l=>b.1[l]?.getD 0))
            (prefixRead n (S.words r n) (fun l=>c.1[l]?.getD 0))) :
    vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let b := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
  let c := printedWordBodyRoster D L hc (E.read r) (List ℕ) y j
  let u := printedDirectCorpusLimitPath S hc tag E r hr x i
  let v := printedDirectCorpusLimitPath S hc tag E r hr y j
  let e := fun l => printedStableLimitTag tag (E.read r l)
  obtain ⟨hh,hm,hw,hp⟩ := hRecord
  change b.1.length=c.1.length at hh
  change b.2.1=c.2.1 at hm
  change List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read r l) (E.read r k)) b.2.2 c.2.2 at hw
  have tagsSame : ∀ {w z : List ℕ},
      List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read r l) (E.read r k)) w z →
      w.map e=z.map e := by
    intro w z H
    induction H with
    | nil => rfl
    | @cons l k us vs he _ ih =>
      simp only [List.map_cons,List.cons.injEq]
      exact ⟨printedStableLimitTags_of_correspond D tag _ _ he,ih⟩
  have ht := tagsSame hw
  apply (printedConcreteMasterCorpus_limit_vertexEq_iff S hc tag E Q T r hr x y i j).mpr
  intro n
  change vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
    (prefixRead n (S.words r n) u) (prefixRead n (S.words r n) v)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hN : n<b.1.length
    · have hN' : n<c.1.length := hh ▸ hN
      have a₀ : prefixRead n (S.words r n) (fun l=>b.1[l]?.getD 0)=prefixRead n (S.words r n) u :=
        printedRawLimitPrefix_agrees b.1 u hN
          (fun l hn=>printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr x i l hn) _
      have b₀ : prefixRead n (S.words r n) (fun l=>c.1[l]?.getD 0)=prefixRead n (S.words r n) v :=
        printedRawLimitPrefix_agrees c.1 v hN'
          (fun l hn=>printedDirectCorpusLimitPath_beforePrefix S hc tag E r hr y j l hn) _
      have H := hp n hN hN'
      change vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
        (prefixRead n (S.words r n) (fun l=>b.1[l]?.getD 0))
        (prefixRead n (S.words r n) (fun l=>c.1[l]?.getD 0)) at H
      rw [a₀,b₀] at H
      exact H
    · have ha : b.1.length≤n := Nat.le_of_not_gt hN
      have hb : c.1.length≤n := hh ▸ ha
      have hA := printedDirectCorpusLimitPath_afterPrefix S hc tag E r hr x i n ha
      have hB := printedDirectCorpusLimitPath_afterPrefix S hc tag E r hr y j n hb
      dsimp only at hA hB
      have H := hLower n u v (fun m he => ih m (by omega))
      simp only [printedCorpusRungBody,printedRungSlot_prefixRead] at H
      rw [hA,hB] at H
      refine H ?_ rfl rfl (printedDirectLimitWords_of_correspond S hc tag E r hr x y n _ _ hw)
      change printedDirectStartNumber b.1.length b.2.1 n (b.2.2.map e) =
        printedDirectStartNumber c.1.length c.2.1 n (c.2.2.map e)
      rw [hh,hm,ht]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_limit_reverse
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedNumberedBodyAt {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) : NumberedSuccessorBody :=
  successorBodyRoster (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x
    ((printedDiagramAddressData S).atlas.slot r i)

def printedHasParent {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a}
    (p : Option (ParentSpec r)) (parent j : ℕ) : Prop :=
  match p with
  | none => True
  | some q => q.parent j=parent

theorem printedNumberedBody_at_fixed_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ) (B : NumberedSuccessorBody)
    (hB : LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x B) :
    ∃ i, printedHasParent (D:=printedDiagramSpec S) p parent i ∧
      printedNumberedBodyAt S hc E r s x i=B := by
  let D := printedDiagramSpec S
  let A := (printedDiagramAddressData S).atlas
  let n := printedSuccessorBodyPosition D L hc s r (E.read s) (E.read r) x B hB
  have hN := (printedSuccessorBodyPosition_read D L hc s r (E.read s) (E.read r) x B hB n).mp rfl
  cases p with
  | none =>
    refine ⟨A.canon r n,trivial,?_⟩
    change successorBodyRoster D L hc s r (E.read s) (E.read r) x (A.slot r (A.canon r n))=B
    rw [A.readCanon]
    exact hN
  | some P =>
    have hp : parentSpec (D.shape r)=some P := by rw [h]; rfl
    obtain ⟨i,hi,hi'⟩ := A.under r P hp parent n
    refine ⟨i,?_,?_⟩
    · change P.parent i=parent
      unfold parentRef at hi'
      rw [hp] at hi'
      exact congrArg Prod.snd (Option.some.inj hi')
    · change successorBodyRoster D L hc s r (E.read s) (E.read r) x (A.slot r i)=B
      rw [hi]
      exact hN

/-- Varying the actual integer field provides an injective donor
family in any parent, while keeping the full main word and all
requested triples fixed. No genericity of the input is assumed. -/
theorem printedNumberedBody_integer_donor {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ) (B : NumberedSuccessorBody)
    (hB : LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x B) :
    ∃ i : ℕ→ℕ, Injective i ∧ ∀ m, printedHasParent (D:=printedDiagramSpec S) p parent (i m) ∧
      printedNumberedBodyAt S hc E r s x (i m)=(m,B.2) := by
  have he (m : ℕ) : ∃ i, printedHasParent (D:=printedDiagramSpec S) p parent i ∧
      printedNumberedBodyAt S hc E r s x i=(m,B.2) :=
    printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x parent _ hB
  choose i hi using he
  refine ⟨i,?_ ,hi⟩
  intro m n hEq
  have h := (hi m).2.symm.trans ((congrArg (printedNumberedBodyAt S hc E r s x) hEq).trans (hi n).2)
  exact congrArg Prod.fst h

theorem printedNumberedBody_integer_donor_fresh {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent : ℕ) (B : NumberedSuccessorBody)
    (hB : LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x B)
    (M : Set ℕ) (hM : M.Infinite) (F : Finset ℕ) :
    ∃ m∈M, ∃ i∉F, printedHasParent (D:=printedDiagramSpec S) p parent i ∧
      printedNumberedBodyAt S hc E r s x i=(m,B.2) := by
  obtain ⟨i,hI,hi⟩ := printedNumberedBody_integer_donor S hc E r s hs hlt p h x parent B hB
  have hInf : (i '' M).Infinite := hM.image hI.injOn
  obtain ⟨j,⟨m,hm,rfl⟩,hj⟩ := hInf.exists_notMem_finset F
  exact ⟨m,hm,i m,hj,hi m⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedNumberedBody_integer_donor_fresh
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedSemanticKeyPositions_at {a : Ordinal.{u}} (D : DiagramSpec a)
    {s : Rank a} (x : Diagram D) (p : PrintedAlphabetName D s) (U : List (PrintedAlphabetName D s)) (n : ℕ) :
    n∈printedSemanticKeyPositions D x p U ↔
      ∃ h : n<U.length, AlphabetNameEq D x x p (U[n]'h) := by
  unfold printedSemanticKeyPositions
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    obtain ⟨hm,he⟩ := List.mem_filter.mp hk
    obtain ⟨_,hn,hv⟩ := List.mem_zipIdx (x:=k.1) (i:=k.2) (by simpa using hm)
    simp only [Nat.zero_add,Nat.sub_zero] at hn hv
    exact ⟨hn,hv ▸ of_decide_eq_true he⟩
  · rintro ⟨h,he⟩
    refine List.mem_map.mpr ⟨(U[n]'h,n),List.mem_filter.mpr ⟨?_,decide_eq_true he⟩,rfl⟩
    have hp : n < U.zipIdx.length := by simpa using h
    have H := List.getElem_mem hp
    rw [List.getElem_zipIdx,Nat.zero_add] at H
    exact H

theorem printedPositions_nonempty {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {s : Rank a} (x : Diagram D) (p : PrintedAlphabetName D s)
    (U : List (PrintedAlphabetName D s)) (h : p∈U) :
    (printedSemanticKeyPositions D x p U).isEmpty=false := by
  obtain ⟨j,hj,hp⟩ := List.mem_iff_getElem.mp h
  have H := (printedSemanticKeyPositions_at D x p U j).mpr
    ⟨hj,hp ▸ alphabetNameEq_refl D L hc x p⟩
  cases e : printedSemanticKeyPositions D x p U with
  | nil => simp [e] at H
  | cons => rfl

theorem printedAlphabetTestBank_cover {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {x y : Diagram D} {b : Ordinal.{u}} (hb : Prefix D b x y)
    {s : Rank a} (hs : s.1 < b) (K J : List (PrintedAlphabetName D s)) :
    ∃ U V : List (PrintedAlphabetName D s),
      List.Forall₂ (AlphabetNameEq D x y) U V ∧
      (∀ p∈K, p∈U) ∧ (∀ q∈J, q∈V) := by
  have mateX : ∀ p : PrintedAlphabetName D s, ∃ q, AlphabetNameEq D x y p q :=
    printedNameCounterpart_below_prefix D hb hs
  have mateY : ∀ q : PrintedAlphabetName D s, ∃ p, AlphabetNameEq D x y p q := by
    intro q
    have hB := (prefixEquivalence L hc D b).symm hb
    obtain ⟨p,hP⟩ := printedNameCounterpart_below_prefix D hB hs q
    exact ⟨p,alphabetNameEq_symm D L hc hP⟩
  have H (w : List (PrintedAlphabetName D s)) :
      ∃ z, List.Forall₂ (AlphabetNameEq D x y) w z := by
    induction w with
    | nil => exact ⟨[],.nil⟩
    | cons p ps ih =>
      obtain ⟨q,hq⟩ := mateX p
      obtain ⟨qs,hqs⟩ := ih
      exact ⟨q::qs,.cons hq hqs⟩
  have H' (w : List (PrintedAlphabetName D s)) :
      ∃ z, List.Forall₂ (AlphabetNameEq D x y) z w := by
    induction w with
    | nil => exact ⟨[],.nil⟩
    | cons q qs ih =>
      obtain ⟨p,hp⟩ := mateY q
      obtain ⟨ps,hps⟩ := ih
      exact ⟨p::ps,.cons hp hps⟩
  obtain ⟨K',hK⟩ := H K
  obtain ⟨J',hJ⟩ := H' J
  exact ⟨K++J',K'++J,printedForall₂_append hK hJ,
    fun _ h=>List.mem_append.mpr (Or.inl h),fun _ h=>List.mem_append.mpr (Or.inr h)⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSemanticKeyPositions_at
#print axioms InvariantsUniversality.Chapter4.Interval.printedAlphabetTestBank_cover
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000 in
/-- Literal restriction comparison is complete over the whole common
predecessor. Arbitrary cofinal finite tests are not assumed:
the retained keys are explicitly inserted, and vector differences
are detected by one additional test and retained by truncation. -/
theorem printedLiteralRestriction_complete {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) {x y : Diagram D}
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (hP : Prefix D r.1 x y)
    (b c : PrintedLiteralSuccessorFields D r s) :
    PrintedLiteralFieldsCorrespond D x y b c ↔
      ∀ U V : List (PrintedAlphabetName D s), List.Forall₂ (AlphabetNameEq D x y) U V →
        printedLiteralRestriction D r s hs hlt pa h x b U =
          printedLiteralRestriction D r s hs hlt pa h y c V := by
  constructor
  · intro he U V hU
    exact printedLiteralRestriction_semantic D L hc r s hs hlt pa h hP he hU
  · intro hA
    let W := fun z word U => printedSuccessorWordProfile D r s hs hlt pa h z word U
    let kx := b.2.2.2.2
    let ky := c.2.2.2.2
    let tr (z : Diagram D) (U : List (PrintedAlphabetName D s)) (t : PrintedUpperFieldTriples D r s) :
        List ℕ × ℕ × PrintedLetterVector :=
      (printedSemanticKeyPositions D z t.1 U,t.2.1,W z t.2.2 U)
    let keep := fun (t : List ℕ × ℕ × PrintedLetterVector) => !t.1.isEmpty
    have e₀ := hA [] [] .nil
    have hM : b.1=c.1 := congrArg (fun R : PrintedRestrictionCode=>R.1) e₀
    have hL : b.2.1=c.2.1 := congrArg (fun R : PrintedRestrictionCode=>R.2.1) e₀
    have hpar : List.Forall₂ (AlphabetNameEq D x y) b.2.2.1 c.2.2.1 := by
      by_contra hn
      obtain ⟨U,V,_,hU,hne⟩ := printedSuccessorWord_finite_separation D L hc r s hs hlt pa h hP _ _ hn
      exact hne (congrArg (fun R : PrintedRestrictionCode=>R.2.2.1) (hA U V hU))
    have hmain : List.Forall₂ (AlphabetNameEq D x y) b.2.2.2.1 c.2.2.2.1 := by
      by_contra hn
      obtain ⟨U,V,_,hU,hne⟩ := printedSuccessorWord_finite_separation D L hc r s hs hlt pa h hP _ _ hn
      exact hne (congrArg (fun R : PrintedRestrictionCode=>R.2.2.2.1) (hA U V hU))
    obtain ⟨K,J,hK,hLeft,hRight⟩ :=
      printedAlphabetTestBank_cover D L hc hP hlt (kx.map Prod.fst) (ky.map Prod.fst)
    have hKeep (z : Diagram D) (a : List (PrintedUpperFieldTriples D r s)) (U : List (PrintedAlphabetName D s))
        (hU : ∀ t∈a, t.1∈U) :
        ((a.map (tr z U)).filter keep) = a.map (tr z U) := by
      refine List.filter_eq_self.mpr (fun q hq=>?_ )
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      have e := printedPositions_nonempty D L hc z t.1 U (hU t ht)
      simp only [keep,tr,e,Bool.not_false]
    have tripComparison (U V : List (PrintedAlphabetName D s)) (hU : List.Forall₂ (AlphabetNameEq D x y) U V) :
        kx.map (tr x (U++K)) = ky.map (tr y (V++J)) := by
      have he := congrArg (fun R : PrintedRestrictionCode=>R.2.2.2.2)
        (hA (U++K) (V++J) (printedForall₂_append hU hK))
      change ((kx.map (tr x (U++K))).filter keep) = ((ky.map (tr y (V++J))).filter keep) at he
      rw [hKeep x kx (U++K) (fun t ht => List.mem_append_right _
          (hLeft _ (List.mem_map_of_mem ht))),
          hKeep y ky (V++J) (fun t ht => List.mem_append_right _
          (hRight _ (List.mem_map_of_mem ht)))] at he
      exact he
    have hLen : kx.length=ky.length := by
      simpa only [List.length_map] using congrArg List.length (tripComparison [] [] .nil)
    refine ⟨hM,hL,hpar,hmain,List.forall₂_iff_get.mpr ⟨hLen,fun n hn hk=>?_⟩⟩
    let tx := kx.get ⟨n,hn⟩
    let ty := ky.get ⟨n,hk⟩
    have hT (U V : List (PrintedAlphabetName D s)) (hU : List.Forall₂ (AlphabetNameEq D x y) U V) :
        tr x (U++K) tx=tr y (V++J) ty := by
      have he := List.getElem_of_eq (tripComparison U V hU) (i:=n) (by simpa only [List.length_map] using hn)
      simpa only [tx,ty,List.get_eq_getElem,List.getElem_map] using he
    have hE : tr x K tx=tr y J ty := hT [] [] .nil
    have hKeyPos : printedSemanticKeyPositions D x tx.1 K=printedSemanticKeyPositions D y ty.1 J :=
      congrArg (fun t : List ℕ × ℕ × PrintedLetterVector=>t.1) hE
    have hKey : AlphabetNameEq D x y tx.1 ty.1 := by
      have hmem : tx.1∈K := hLeft _ (List.mem_map_of_mem (List.get_mem _ _))
      obtain ⟨j,hj,hp⟩ := List.mem_iff_getElem.mp hmem
      have hpos : j∈printedSemanticKeyPositions D x tx.1 K :=
        (printedSemanticKeyPositions_at D x tx.1 K j).mpr
          ⟨hj,hp ▸ alphabetNameEq_refl D L hc x tx.1⟩
      obtain ⟨hj',hQ⟩ := (printedSemanticKeyPositions_at D y ty.1 J j).mp (hKeyPos ▸ hpos)
      have hXY := hK.get hj hj'
      exact alphabetNameEq_trans D L hc (hp.symm ▸ hXY) (alphabetNameEq_symm D L hc hQ)
    have hi : tx.2.1=ty.2.1 := congrArg (fun t : List ℕ × ℕ × PrintedLetterVector=>t.2.1) hE
    change PrintedLiteralTriplesCorrespond D x y tx ty
    refine ⟨hKey,hi,?_⟩
    by_contra hnw
    obtain ⟨U,V,_,hU,hne⟩ := printedSuccessorWord_finite_separation D L hc r s hs hlt pa h hP _ _ hnw
    have hZ : W x tx.2.2 (U++K)=W y ty.2.2 (V++J) :=
      congrArg (fun t : List ℕ × ℕ × PrintedLetterVector=>t.2.2) (hT U V hU)
    have hLenU := hU.length_eq
    apply hne
    have hx := printedSuccessorWordProfile_truncate D r s hs hlt pa h x tx.2.2 U K
    have hy := printedSuccessorWordProfile_truncate D r s hs hlt pa h y ty.2.2 V J
    change printedTruncateVector U.length (W x tx.2.2 (U++K))=W x tx.2.2 U at hx
    change printedTruncateVector V.length (W y ty.2.2 (V++J))=W y ty.2.2 V at hy
    rw [hZ,hLenU] at hx
    exact hx.symm.trans hy

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLiteralRestriction_complete
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedSemanticKeyPositions_append {a : Ordinal.{u}} (D : DiagramSpec a)
    {s : Rank a} (x : Diagram D) (key : PrintedAlphabetName D s)
    (U V : List (PrintedAlphabetName D s)) :
    printedSemanticKeyPositions D x key (U++V) =
      printedSemanticKeyPositions D x key U ++
        (printedSemanticKeyPositions D x key V).map (U.length+·) := by
  have shift (W : List (PrintedAlphabetName D s)) (n : ℕ) :
      ∀ m, W.zipIdx (n+m)=(W.zipIdx m).map (fun t=>(t.1,n+t.2)) := by
    induction W with
    | nil => intro m; rfl
    | cons w ws ih =>
      intro m
      simp only [List.zipIdx_cons,List.map_cons]
      rw [Nat.add_assoc,ih]
  unfold printedSemanticKeyPositions
  rw [List.zipIdx_append,List.filter_append,List.map_append]
  congr 1
  rw [Nat.zero_add,← Nat.add_zero U.length,shift,List.filter_map,List.map_map,List.map_map]
  rfl

theorem printedSemanticKeyPositions_drop {a : Ordinal.{u}} (D : DiagramSpec a)
    {s : Rank a} (x : Diagram D) (key : PrintedAlphabetName D s)
    (U V : List (PrintedAlphabetName D s)) :
    (((printedSemanticKeyPositions D x key (U++V)).filter (fun n=>decide (U.length≤n))).map
      (·-U.length)) = printedSemanticKeyPositions D x key V := by
  rw [printedSemanticKeyPositions_append,List.filter_append,List.map_append]
  have he : (printedSemanticKeyPositions D x key U).filter (fun n=>decide (U.length≤n))=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro j hj
    obtain ⟨h,_⟩ := (printedSemanticKeyPositions_at D x key U j).mp hj
    simp [not_le_of_gt h]
  rw [he,List.map_nil,List.nil_append,List.filter_map,List.filter_eq_self.mpr]
  · simp only [List.map_map,Function.comp_def,Nat.add_sub_cancel_left]
    change List.map id _ = _
    exact List.map_id _
  · intro j _
    change decide (U.length≤U.length+j)=true
    exact decide_eq_true (Nat.le_add_right _ _)

def printedDropVector (n : ℕ) (w : PrintedLetterVector) : PrintedLetterVector :=
  w.map (fun p=>(p.1,p.2.drop n))

theorem printedSuccessorWordProfile_drop {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (x : Diagram D)
    (w : List (PrintedAlphabetName D r)) (U V : List (PrintedAlphabetName D s)) :
    printedDropVector U.length (printedSuccessorWordProfile D r s hs hlt pa h x w (U++V)) =
      printedSuccessorWordProfile D r s hs hlt pa h x w V := by
  unfold printedDropVector printedSuccessorWordProfile
  rw [List.map_map,List.map_inj_left]
  intro p _
  simp

def printedDropRestriction (n : ℕ) (B : PrintedRestrictionCode) : PrintedRestrictionCode :=
  let cut := fun t : List ℕ × ℕ × PrintedLetterVector =>
    (((t.1.filter (fun j=>decide (n≤j))).map (·-n)),t.2.1,printedDropVector n t.2.2)
  (B.1,B.2.1,printedDropVector n B.2.2.1,printedDropVector n B.2.2.2.1,
    (B.2.2.2.2.map cut).filter (fun t=> !t.1.isEmpty))

/-- Insertion after a fixed lifted-parent word leaves all tests in
its chosen suffix readable, including exact retained-triple keys. -/
theorem printedRestriction_drop {a : Ordinal.{u}} (D : DiagramSpec a)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : D.shape r=.successor ⟨s,hlt⟩ hs pa) (x : Diagram D)
    (B : PrintedLiteralSuccessorFields D r s) (U V : List (PrintedAlphabetName D s)) :
    printedDropRestriction U.length (printedLiteralRestriction D r s hs hlt pa h x B (U++V)) =
      printedLiteralRestriction D r s hs hlt pa h x B V := by
  let W := fun U w => printedSuccessorWordProfile D r s hs hlt pa h x w U
  let tr := fun U (t : PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r)) =>
    (printedSemanticKeyPositions D x t.1 U,t.2.1,W U t.2.2)
  let cut := fun t : List ℕ × ℕ × PrintedLetterVector =>
    ((t.1.filter (fun j=>decide (U.length≤j))).map (·-U.length),t.2.1,printedDropVector U.length t.2.2)
  let keep := fun t : List ℕ × ℕ × PrintedLetterVector => !t.1.isEmpty
  have hCut (t : PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r)) : cut (tr (U++V) t)=tr V t := by
    apply Prod.ext (printedSemanticKeyPositions_drop D x t.1 U V)
    exact Prod.ext rfl (printedSuccessorWordProfile_drop D r s hs hlt pa h x t.2.2 U V)
  have hFilter (Q : List (PrintedAlphabetName D s × ℕ × List (PrintedAlphabetName D r))) :
      ((((Q.map (tr (U++V))).filter keep).map cut).filter keep) = (Q.map (tr V)).filter keep := by
    induction Q with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons]
      by_cases hK : keep (tr (U++V) t) = true
      · simp only [List.filter_cons_of_pos,hK,List.map_cons,hCut]
        by_cases h₀ : keep (tr V t) = true <;> simp [List.filter_cons,h₀,ih]
      · have hN : keep (tr V t) = false := by
          have he : (tr (U++V) t).1=[] := by
            simpa [keep,List.isEmpty_iff] using hK
          have h0 := congrArg Prod.fst (hCut t)
          change (((tr (U++V) t).1.filter (fun j=>decide (U.length≤j))).map (·-U.length)) =
            (tr V t).1 at h0
          rw [he,List.filter_nil,List.map_nil] at h0
          simp [keep,h0.symm]
        simp [List.filter_cons,hK,hN,ih]
  unfold printedDropRestriction printedLiteralRestriction
  change (B.1,B.2.1,printedDropVector U.length (W (U++V) B.2.2.1),
    printedDropVector U.length (W (U++V) B.2.2.2.1),
    ((((B.2.2.2.2.map (tr (U++V))).filter keep).map cut).filter keep)) =
      (B.1,B.2.1,W V B.2.2.1,W V B.2.2.2.1,(B.2.2.2.2.map (tr V)).filter keep)
  simp only [W,printedSuccessorWordProfile_drop,hFilter]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedRestriction_drop
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedConcreteMasterCorpus_succ_read {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs pa)
    (x : Diagram (printedDiagramSpec S)) (i j : ℕ) :
    (Eq.mp (congrArg Shape.Entry h) (printedConcreteMasterCorpus S hc tag E Q T x r i) : ℕ→Bool) j =
      printedCorpusSuccessorBit S hc E T r s hs hlt pa h x i j := by
  unfold printedConcreteMasterCorpus printedMasterCorpus
  let D := printedDiagramSpec S
  let R := fun k hk => printedDirectCorpusLimitPath S hc tag E k hk
  have cast (c : Shape r) (e : D.shape r=c) :
      Eq.mp (congrArg Shape.Entry e) (printedMasterCorpusEntry S hc E Q T R r (D.shape r) rfl x i) =
        printedMasterCorpusEntry S hc E Q T R r c e x i := by
    cases e
    rfl
  exact congrFun (cast _ h) j

theorem printedAlphabetNameEq_same_right_word {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {x y : Diagram D} {r : Rank a}
    {u v w : List (PrintedAlphabetName D r)}
    (h₁ : List.Forall₂ (AlphabetNameEq D x y) u v)
    (h₂ : List.Forall₂ (AlphabetNameEq D x y) u w) :
    List.Forall₂ (AlphabetNameEq D y y) v w := by
  have hL := h₁.length_eq.symm.trans h₂.length_eq
  refine List.forall₂_iff_get.mpr ⟨hL,fun j hj hj' => ?_⟩
  have hu : j < u.length := h₁.length_eq.symm ▸ hj
  exact alphabetNameEq_trans D L hc (alphabetNameEq_symm D L hc (h₁.get hu hj)) (h₂.get hu hj')

theorem printedAlphabetNameEq_same_left_word {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {x y : Diagram D} {r : Rank a}
    {u v w : List (PrintedAlphabetName D r)}
    (h₁ : List.Forall₂ (AlphabetNameEq D x y) u w)
    (h₂ : List.Forall₂ (AlphabetNameEq D x y) v w) :
    List.Forall₂ (AlphabetNameEq D x x) u v := by
  have hL := h₁.length_eq.trans h₂.length_eq.symm
  refine List.forall₂_iff_get.mpr ⟨hL,fun j hj hj' => ?_⟩
  have hw : j < w.length := h₁.length_eq ▸ hj
  exact alphabetNameEq_trans D L hc (h₁.get hj hw) (alphabetNameEq_symm D L hc (h₂.get hj' hw))

/-- Successfully matched lower vertices read the same actual upper
bit for corresponding physical bodies and parents. This is the
entire reverse comparison step at a successor, once the earlier
roster correspondence and parent shape have been checked. -/
theorem printedConcreteMasterCorpus_successor_reverse {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs pa)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hPrior : rosterEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) s)
    (hRead : ∀ k l, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) s k l →
      let A := renderedPrintedOutput S hc E x s k
      let B := renderedPrintedOutput S hc E y s l
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (hParent : parentEq (fun q : Before r=>vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) q.1) pa i j)
    (hB : PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
      (printedLiteralSuccessorFields_at S hc E r s pa x i) (printedLiteralSuccessorFields_at S hc E r s pa y j)) :
    vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j := by
  apply (vertexEq_shapeCast _ _ _ _ _ h i j).mpr
  refine ⟨⟨?_,?_⟩,hParent⟩
  · intro k hk
    obtain ⟨l,hL⟩ := hPrior.1 k
    exact ⟨l,by
      rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h y j l,
        ←printedCorpusSuccessorBit_semantic S hc E T r s hs hlt pa h x y i k j l hP hB
          (hRead k l hL).1 (hRead k l hL).2,
        ←printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h x i k]
      exact hk,hL⟩
  · intro l hl
    obtain ⟨k,hL⟩ := hPrior.2 l
    exact ⟨k,by
      rw [printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h x i k,
        printedCorpusSuccessorBit_semantic S hc E T r s hs hlt pa h x y i k j l hP hB
          (hRead k l hL).1 (hRead k l hL).2,
        ←printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h y j l]
      exact hl,hL⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_successor_reverse
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedLiteralFieldsCorrespond_refl {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (x : Diagram D) {r s : Rank a}
    (b : PrintedLiteralSuccessorFields D r s) : PrintedLiteralFieldsCorrespond D x x b b := by
  have hRefl {t : Rank a} (w : List (PrintedAlphabetName D t)) :
      List.Forall₂ (AlphabetNameEq D x x) w w :=
    List.forall₂_iff_get.mpr ⟨rfl,fun j hj hj' => alphabetNameEq_refl D L hc x _⟩
  exact ⟨rfl,rfl,hRefl _,hRefl _,List.forall₂_iff_get.mpr
    ⟨rfl,fun j hj hj' => ⟨alphabetNameEq_refl D L hc x _,rfl,hRefl _⟩⟩⟩

set_option maxHeartbeats 1400000 in
/-- Completeness at a successor reduces to a previously established
catalogue of matching predecessor vertices and the printed lookup
table's two-entry trials. The predecessor catalogue can insert a
finite word after a common lifted-parent word; it need not make
the test word itself the entire lower vertex. -/
theorem printedConcreteMasterCorpus_successor_forward {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (pa : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs pa)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hRead : ∀ k l, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) s k l →
      let A := renderedPrintedOutput S hc E x s k
      let B := renderedPrintedOutput S hc E y s l
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (hCatalogue : ∀ U V : List (PrintedAlphabetName (printedDiagramSpec S) s),
      List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) U V →
      ∃ K J : List (PrintedAlphabetName (printedDiagramSpec S) s), ∃ ℓ : List ℕ,
        K.length=J.length ∧
        ∃ U' V' : List (PrintedAlphabetName (printedDiagramSpec S) s),
        List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x x) U U' ∧
        List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) y y) V V' ∧ ∀ n, ∃ k l,
          vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
            (printedConcreteMasterCorpus S hc tag E Q T y) s k l ∧
          (renderedPrintedOutput S hc E x s k).label=n::ℓ ∧
          (renderedPrintedOutput S hc E y s l).label=n::ℓ ∧
          (renderedPrintedOutput S hc E x s k).word=K++U' ∧
          (renderedPrintedOutput S hc E y s l).word=J++V')
    (hT : ∀ ℓ (A B : PrintedRestrictionCode), A≠B → ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B)
    (he : vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j) :
    parentEq (fun q : Before r=>vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) q.1) pa i j ∧
    PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
      (printedLiteralSuccessorFields_at S hc E r s pa x i) (printedLiteralSuccessorFields_at S hc E r s pa y j) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let b := printedLiteralSuccessorFields_at S hc E r s pa x i
  let c := printedLiteralSuccessorFields_at S hc E r s pa y j
  let X k := printedCorpusSuccessorBit S hc E T r s hs hlt pa h x i k
  let Y l := printedCorpusSuccessorBit S hc E T r s hs hlt pa h y j l
  obtain ⟨hN,hPa⟩ := (vertexEq_shapeCast D (C x) (C y) r _ h i j).mp he
  have hnx (k : ℕ) (hk : X k=true) :
      ∃ l, Y l=true ∧ vertexEq D (C x) (C y) s k l := by
    have e := printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h x i k
    obtain ⟨l,hl,hv⟩ := hN.1 k (e.trans hk)
    exact ⟨l,(printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h y j l).symm.trans hl,hv⟩
  have hny (l : ℕ) (hl : Y l=true) :
      ∃ k, X k=true ∧ vertexEq D (C x) (C y) s k l := by
    have e := printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h y j l
    obtain ⟨k,hk,hv⟩ := hN.2 l (e.trans hl)
    exact ⟨k,(printedConcreteMasterCorpus_succ_read S hc tag E Q T r s hs hlt pa h x i k).symm.trans hk,hv⟩
  have sameX : Prefix D r.1 x x := (prefixEquivalence L hc D r.1).refl x
  have sameY : Prefix D r.1 y y := (prefixEquivalence L hc D r.1).refl y
  have hEqual (k l : ℕ) (hk : vertexEq D (C x) (C y) s k l) : X k=Y l := by
    cases hx : X k <;> cases hy : Y l <;> try rfl
    · obtain ⟨k',hk',hV⟩ := hny l hy
      have h₁ := hRead k l hk
      have h₂ := hRead k' l hV
      have hEq : X k=X k' :=
        printedCorpusSuccessorBit_semantic S hc E T r s hs hlt pa h x x i k i k' sameX
          (printedLiteralFieldsCorrespond_refl D L hc x b) (h₁.1.trans h₂.1.symm)
          (printedAlphabetNameEq_same_left_word D L hc h₁.2 h₂.2)
      simp [hx,hk'] at hEq
    · obtain ⟨l',hl',hV⟩ := hnx k hx
      have h₁ := hRead k l hk
      have h₂ := hRead k l' hV
      have hEq : Y l=Y l' :=
        printedCorpusSuccessorBit_semantic S hc E T r s hs hlt pa h y y j l j l' sameY
          (printedLiteralFieldsCorrespond_refl D L hc y c) (h₁.1.symm.trans h₂.1)
          (printedAlphabetNameEq_same_right_word D L hc h₁.2 h₂.2)
      simp [hy,hl'] at hEq
  refine ⟨hPa,(printedLiteralRestriction_complete D L hc r s hs hlt pa h hP b c).mpr ?_⟩
  intro U V hU
  by_contra hn
  obtain ⟨K,J,ℓ,hLen,U',V',hUx,hVy,hC⟩ := hCatalogue U V hU
  let A := printedLiteralRestriction D r s hs hlt pa h x b (K++U')
  let B := printedLiteralRestriction D r s hs hlt pa h y c (J++V')
  have hAB : A≠B := by
    intro hEq
    apply hn
    have hE := congrArg (printedDropRestriction K.length) hEq
    change printedDropRestriction K.length (printedLiteralRestriction D r s hs hlt pa h x b (K++U')) =
      printedDropRestriction K.length (printedLiteralRestriction D r s hs hlt pa h y c (J++V')) at hE
    have hY := printedRestriction_drop D r s hs hlt pa h y c J V'
    rw [←hLen] at hY
    rw [printedRestriction_drop D r s hs hlt pa h x b K U',hY] at hE
    exact (printedLiteralRestriction_semantic D L hc r s hs hlt pa h sameX
      (printedLiteralFieldsCorrespond_refl D L hc x b) hUx).trans
      (hE.trans (printedLiteralRestriction_semantic D L hc r s hs hlt pa h sameY
        (printedLiteralFieldsCorrespond_refl D L hc y c) hVy).symm)
  obtain ⟨n,hTest⟩ := hT ℓ A B hAB
  obtain ⟨k,l,hV,hLx,hLy,hWx,hWy⟩ := hC n
  have H := hEqual k l hV
  change printedCorpusSuccessorBit S hc E T r s hs hlt pa h x i k =
    printedCorpusSuccessorBit S hc E T r s hs hlt pa h y j l at H
  apply hTest
  unfold printedCorpusSuccessorBit at H
  dsimp only at H
  rwa [hLx,hLy,hWx,hWy] at H

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_successor_forward
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem renderedPrintedOutput_base_data {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : r.1=0)
    (h : (printedDiagramSpec S).shape r=.base hr)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) :
    renderedPrintedOutput S hc E x r i =
      renderPrintedBottom E (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) Unit x i) := by
  have e : (⟨(printedDiagramSpec S).shape r,rfl⟩ :
      {sh : Shape r // (printedDiagramSpec S).shape r=sh})=⟨.base hr,h⟩ := Subtype.ext h
  rw [renderedPrintedOutput_unfold,e]
  rfl

theorem renderedPrintedOutput_limit_data {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) :
    let D := printedDiagramSpec S
    let b := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
    let old (j : Fin b.1.length) := renderedPrintedOutput S hc E x (scheduleLadder L r hr j.1).1
      (renderedFinitePrefixNode b.1 j (S.words r))
    renderedPrintedOutput S hc E x r i =
      renderPrintedLimit E b (List.ofFn (fun j => (old j).label))
        (List.ofFn (fun j =>
          (old j).word.map (fun e=>printedNameLift D (scheduleLadder L r hr j.1).1 e r
            (scheduleLadder L r hr j.1).2.le))) := by
  have e : (⟨(printedDiagramSpec S).shape r,rfl⟩ :
      {sh : Shape r // (printedDiagramSpec S).shape r=sh}) =
      ⟨.limit hr (scheduleLadder L r hr) (S.words r),scheduleShape_limit S r hr⟩ :=
    Subtype.ext (scheduleShape_limit S r hr)
  dsimp only
  rw [renderedPrintedOutput_unfold,e]
  rfl

theorem renderedPrintedOutput_successor_data {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) :
    let D := printedDiagramSpec S
    let parentData : List ℕ × List (PrintedAlphabetName D r) :=
      match p with
      | none => ([],[])
      | some q =>
        let old := renderedPrintedOutput S hc E x q.rank.1 (q.parent i)
        (old.label,old.word.map (fun e=>printedNameLift D q.rank.1 e r q.rank.2.le))
    renderedPrintedOutput S hc E x r i =
      renderPrintedSuccessor E (show printedAllowsMarker D r s from by
        change printedAllowsMarker (printedDiagramSpec S) r s
        rw [printedAllowsMarker,h])
        (printedNumberedBodyAt S hc E r s x i) parentData.1 parentData.2 := by
  have e : (⟨(printedDiagramSpec S).shape r,rfl⟩ :
      {sh : Shape r // (printedDiagramSpec S).shape r=sh})=⟨.successor ⟨s,hlt⟩ hs p,h⟩ :=
    Subtype.ext h
  dsimp only
  rw [renderedPrintedOutput_unfold,e]
  cases p <;> rfl

def printedCanonicalTestNumbers {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {r : Rank a}
    (E : PrintedAlphabetEnumerators D) (x : Diagram D) (U : List (PrintedAlphabetName D r)) : List ℕ :=
  U.map (printedFirstNameIndex D L hc E x)

theorem printedCanonicalTestNumbers_spec {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {r : Rank a} (E : PrintedAlphabetEnumerators D)
    (x : Diagram D) (U : List (PrintedAlphabetName D r)) :
    let u := printedCanonicalTestNumbers D L hc E x U
    (∀ n∈u, firstAlphabetOccurrence D L hc (E.read r) x n=n) ∧
    List.Forall₂ (AlphabetNameEq D x x) U (u.map (E.read r)) := by
  unfold printedCanonicalTestNumbers
  constructor
  · intro n H
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp H
    exact (printedFirstNameIndex_represents D L hc E x p).1
  · induction U with
    | nil => exact .nil
    | cons p ps ih =>
      exact .cons (alphabetNameEq_symm D L hc (printedFirstNameIndex_represents D L hc E x p).2) ih

theorem printedForall₂_alphabet_rebase_words {a : Ordinal.{u}} (D : DiagramSpec a) (L : LadderSystem.{u})
    (hc : Countable (Rank a)) {r : Rank a}
    {x y : Diagram D} {U V U' V' : List (PrintedAlphabetName D r)}
    (h : List.Forall₂ (AlphabetNameEq D x y) U V)
    (hx : List.Forall₂ (AlphabetNameEq D x x) U U')
    (hy : List.Forall₂ (AlphabetNameEq D y y) V V') :
    List.Forall₂ (AlphabetNameEq D x y) U' V' := by
  refine List.forall₂_iff_get.mpr ⟨hx.length_eq.symm.trans (h.length_eq.trans hy.length_eq),?_⟩
  intro n hn hn'
  have hU : n<U.length := hx.length_eq.symm ▸ hn
  have hV : n<V.length := hy.length_eq.symm ▸ hn'
  exact alphabetNameEq_trans D L hc (alphabetNameEq_symm D L hc (hx.get hU hn))
    (alphabetNameEq_trans D L hc (h.get hU hV) (hy.get hV hn'))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.renderedPrintedOutput_successor_data
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def PrintedAlignedWordCatalogue {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (x y : Diagram (printedDiagramSpec S)) : Prop :=
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  ∀ U V : List (PrintedAlphabetName D r), List.Forall₂ (AlphabetNameEq D x y) U V →
    ∃ K J : List (PrintedAlphabetName D r), ∃ ℓ : List ℕ,
      K.length=J.length ∧
      ∃ U' V' : List (PrintedAlphabetName D r),
        List.Forall₂ (AlphabetNameEq D x x) U U' ∧
        List.Forall₂ (AlphabetNameEq D y y) V V' ∧ ∀ m, ∃ i j,
          vertexEq D (C x) (C y) r i j ∧
          (renderedPrintedOutput S hc E x r i).label=m::ℓ ∧
          (renderedPrintedOutput S hc E y r j).label=m::ℓ ∧
          (renderedPrintedOutput S hc E x r i).word=K++U' ∧
          (renderedPrintedOutput S hc E y r j).word=J++V'

theorem printedAlignedWordCatalogue_base {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) :
    PrintedAlignedWordCatalogue S hc tag E Q T r x y := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  intro U V hUV
  let I := printedCanonicalTestNumbers D L hc E x U
  let J := printedCanonicalTestNumbers D L hc E y V
  obtain ⟨hI,hx⟩ := printedCanonicalTestNumbers_spec D L hc E x U
  obtain ⟨hJ,hy⟩ := printedCanonicalTestNumbers_spec D L hc E y V
  have hWord := printedForall₂_alphabet_rebase_words D L hc hUV hx hy
  have hLen : I.length=J.length := by simpa only [List.length_map] using hWord.length_eq
  refine ⟨[],[],[I.length],rfl,I.map (E.read r),J.map (E.read r),hx,hy,fun m=>?_⟩
  let f := printedWordBodyRoster D L hc (E.read r) Unit x
  let g := printedWordBodyRoster D L hc (E.read r) Unit y
  have hf : (((),m,I) : NumberedWordBody Unit) ∈ range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2]
    exact hI
  have hg : (((),m,J) : NumberedWordBody Unit) ∈ range g := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit y).2]
    exact hJ
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  have hB : vertexEq D (C x) (C y) r i j := by
    apply (vertexEq_shapeCast D _ _ r _ h i j).mpr
    change Eq.mp (congrArg Shape.Entry h) (C x r i)=Eq.mp (congrArg Shape.Entry h) (C y r j)
    rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h x i,
      printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h y j]
    unfold printedCorpusBottom
    apply (printedBottomBodyReal_complete S E Q r hr h x y _ _).mpr
    change (f i).2.1=(g j).2.1 ∧ List.Forall₂ (AlphabetNameEq D x y)
      ((f i).2.2.map (E.read r)) ((g j).2.2.map (E.read r))
    rw [hi,hj]
    exact ⟨rfl,hWord⟩
  refine ⟨i,j,hB,?_⟩
  rw [renderedPrintedOutput_base_data S hc E r hr h x i,renderedPrintedOutput_base_data S hc E r hr h y j]
  change (renderPrintedBottom E (f i)).label=m::[I.length] ∧
    (renderPrintedBottom E (g j)).label=m::[I.length] ∧
    (renderPrintedBottom E (f i)).word=[]++I.map (E.read r) ∧
    (renderPrintedBottom E (g j)).word=[]++J.map (E.read r)
  rw [hi,hj]
  simp [renderPrintedBottom,hLen]

theorem printedRenderedLimit_empty_prefix {a : Ordinal.{u}} {D : DiagramSpec a} {r : Rank a}
    (E : PrintedAlphabetEnumerators D) (b : NumberedWordBody (List ℕ))
    (h : b.1=[]) (oldLabels : Fin b.1.length→List ℕ)
    (oldWords : Fin b.1.length→List (PrintedAlphabetName D r)) :
    renderPrintedLimit E b (List.ofFn oldLabels) (List.ofFn oldWords) =
      ⟨[b.2.1,b.2.2.length,0],b.2.2.map (E.read r)⟩ := by
  have hx : List.ofFn oldLabels=[] := List.length_eq_zero_iff.mp (by simp [h])
  have hy : List.ofFn oldWords=[] := List.length_eq_zero_iff.mp (by simp [h])
  simp [renderPrintedLimit,h,hx,hy]

theorem printedAlignedWordCatalogue_limit {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S))
    (hLower : let D := printedDiagramSpec S
      let C := printedConcreteMasterCorpus S hc tag E Q T
      ∀ (n : ℕ) (u v : ℕ→ℕ), let t := (scheduleLadder L r hr n).1
        let p := prefixRead n (S.words r n) u
        let q := prefixRead n (S.words r n) v
        let A := printedCorpusRungBody S hc E r hr x n p
        let B := printedCorpusRungBody S hc E r hr y n q
        (∀ m, n=m+1 → vertexEq D (C x) (C y) (scheduleLadder L r hr m).1
          (prefixRead m (S.words r m) u) (prefixRead m (S.words r m) v)) →
        A.1=B.1 → A.2.2=[] → B.2.2=[] →
        List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read t l) (E.read t k)) A.2.1 B.2.1 →
        vertexEq D (C x) (C y) t p q) :
    PrintedAlignedWordCatalogue S hc tag E Q T r x y := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  intro U V hUV
  let I := printedCanonicalTestNumbers D L hc E x U
  let J := printedCanonicalTestNumbers D L hc E y V
  obtain ⟨hI,hx⟩ := printedCanonicalTestNumbers_spec D L hc E x U
  obtain ⟨hJ,hy⟩ := printedCanonicalTestNumbers_spec D L hc E y V
  have hWord := printedForall₂_alphabet_rebase_words D L hc hUV hx hy
  have hLen : I.length=J.length := by simpa only [List.length_map] using hWord.length_eq
  refine ⟨[],[],[I.length,0],rfl,I.map (E.read r),J.map (E.read r),hx,hy,fun m=>?_⟩
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  let g := printedWordBodyRoster D L hc (E.read r) (List ℕ) y
  have hf : (([],m,I) : NumberedWordBody (List ℕ)) ∈ range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).2]
    exact hI
  have hg : (([],m,J) : NumberedWordBody (List ℕ)) ∈ range g := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) y).2]
    exact hJ
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  have hB : vertexEq D (C x) (C y) r i j := by
    apply printedConcreteMasterCorpus_limit_reverse S hc tag E Q T r hr x y i j hLower
    change (f i).1.length=(g j).1.length ∧ (f i).2.1=(g j).2.1 ∧
      List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read r l) (E.read r k)) (f i).2.2 (g j).2.2 ∧ _
    have H0 (n : ℕ) : ¬ n<(f i).1.length := by simp [hi]
    refine ⟨by rw [hi,hj],by rw [hi,hj],?_ ,fun n hn _=>False.elim (H0 n hn)⟩
    rw [hi,hj]
    exact (List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp hWord))
  refine ⟨i,j,hB,?_⟩
  have hxRender : renderedPrintedOutput S hc E x r i =
      ⟨[m,I.length,0],I.map (E.read r)⟩ := by
    rw [renderedPrintedOutput_limit_data S hc E r hr x i]
    dsimp only
    rw [printedRenderedLimit_empty_prefix E (f i) (congrArg Prod.fst hi)]
    change (⟨[(f i).2.1,(f i).2.2.length,0],(f i).2.2.map (E.read r)⟩ :
      PrintedRenderedOutput D r) = _
    rw [hi]
  have hyRender : renderedPrintedOutput S hc E y r j =
      ⟨[m,J.length,0],J.map (E.read r)⟩ := by
    rw [renderedPrintedOutput_limit_data S hc E r hr y j]
    dsimp only
    rw [printedRenderedLimit_empty_prefix E (g j) (congrArg Prod.fst hj)]
    change (⟨[(g j).2.1,(g j).2.2.length,0],(g j).2.2.map (E.read r)⟩ :
      PrintedRenderedOutput D r) = _
    rw [hj]
  rw [hxRender,hyRender,hLen]
  exact ⟨rfl,rfl,rfl,rfl⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedAlignedWordCatalogue_limit
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedCatalogueParentData {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a)
    (p : Option (ParentSpec r)) (x : Diagram (printedDiagramSpec S)) (parent : ℕ) :
    List ℕ × List (PrintedAlphabetName (printedDiagramSpec S) r) :=
  match p with
  | none => ([],[])
  | some q =>
    let old := renderedPrintedOutput S hc E x q.rank.1 parent
    (old.label,old.word.map (fun e=>printedNameLift (printedDiagramSpec S) q.rank.1 e r q.rank.2.le))

theorem printedCatalogueParentData_semantic {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a)
    (p : Option (ParentSpec r)) (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hRead : ∀ q, p=some q →
      let A := renderedPrintedOutput S hc E x q.rank.1 i
      let B := renderedPrintedOutput S hc E y q.rank.1 j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word) :
    let A := printedCatalogueParentData S hc E r p x i
    let B := printedCatalogueParentData S hc E r p y j
    A.1=B.1 ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.2 B.2 := by
  cases p with
  | none => exact ⟨rfl,.nil⟩
  | some q =>
    obtain ⟨h,qWord⟩ := hRead q rfl
    refine ⟨h,?_⟩
    let D := printedDiagramSpec S
    let lift := fun e=>printedNameLift D q.rank.1 e r q.rank.2.le
    change List.Forall₂ (AlphabetNameEq D x y)
      (((renderedPrintedOutput S hc E x q.rank.1 i).word).map lift)
      (((renderedPrintedOutput S hc E y q.rank.1 j).word).map lift)
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    have hAll : ∀ {a b : List (PrintedAlphabetName D q.rank.1)},
        List.Forall₂ (AlphabetNameEq D x y) a b →
        List.Forall₂ (fun e f=>AlphabetNameEq D x y (lift e) (lift f)) a b := by
      intro a b hAB
      induction hAB with
      | nil => exact .nil
      | cons h₀ _ ih =>
        exact .cons ((printedNameLift_preserves_reflects D x y q.rank.1 r q.rank.2.le _ _).mpr h₀) ih
    exact hAll qWord

theorem printedCatalogueSuccessor_body_render {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x : Diagram (printedDiagramSpec S)) (parent i m : ℕ) (U : List ℕ)
    (hPar : printedHasParent (D:=printedDiagramSpec S) p parent i)
    (hBody : printedNumberedBodyAt S hc E r s x i=(m,U,[])) :
    let P := printedCatalogueParentData S hc E r p x parent
    let A := renderedPrintedOutput S hc E x r i
    printedLiteralSuccessorFields_at S hc E r s p x i =
      (m,P.1,P.2,U.map (E.read r),[]) ∧
    A.label=[m,P.1.length,P.2.length,U.length,0]++P.1 ∧
    A.word=P.2++U.map (E.read r) := by
  let D := printedDiagramSpec S
  let P := printedCatalogueParentData S hc E r p x parent
  refine ⟨?_,?_⟩
  · unfold printedLiteralSuccessorFields_at
    dsimp only
    change ((printedNumberedBodyAt S hc E r s x i).1,_,_,(printedNumberedBodyAt S hc E r s x i).2.1.map (E.read r),
      (printedNumberedBodyAt S hc E r s x i).2.2.map _)=(m,P.1,P.2,U.map (E.read r),[])
    rw [hBody]
    cases p with
    | none => rfl
    | some q =>
      change q.parent i=parent at hPar
      simp only [P,printedCatalogueParentData,hPar]
      rfl
  · change (renderedPrintedOutput S hc E x r i).label=_ ∧
      (renderedPrintedOutput S hc E x r i).word=_
    rw [renderedPrintedOutput_successor_data S hc E r s hs hlt p h x i]
    dsimp only
    rw [hBody]
    cases p with
    | none => simp [P,printedCatalogueParentData,renderPrintedSuccessor]
    | some q =>
      change q.parent i=parent at hPar
      simp [P,printedCatalogueParentData,hPar,renderPrintedSuccessor]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedCatalogueSuccessor_body_render
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedAlignedWordCatalogue_succ {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hPrior : rosterEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) s)
    (hRead : ∀ k l, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) s k l →
      let A := renderedPrintedOutput S hc E x s k
      let B := renderedPrintedOutput S hc E y s l
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (px py : ℕ)
    (hParent : ∀ q, p=some q →
      vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) q.rank.1 px py)
    (hParentRead : ∀ q, p=some q →
      let A := renderedPrintedOutput S hc E x q.rank.1 px
      let B := renderedPrintedOutput S hc E y q.rank.1 py
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word) :
    PrintedAlignedWordCatalogue S hc tag E Q T r x y := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  intro U V hUV
  let I := printedCanonicalTestNumbers D L hc E x U
  let J := printedCanonicalTestNumbers D L hc E y V
  obtain ⟨hI,hx⟩ := printedCanonicalTestNumbers_spec D L hc E x U
  obtain ⟨hJ,hy⟩ := printedCanonicalTestNumbers_spec D L hc E y V
  have hWord := printedForall₂_alphabet_rebase_words D L hc hUV hx hy
  have hLen : I.length=J.length := by simpa only [List.length_map] using hWord.length_eq
  let A := printedCatalogueParentData S hc E r p x px
  let B := printedCatalogueParentData S hc E r p y py
  have hAgree := printedCatalogueParentData_semantic S hc E r p x y px py hParentRead
  have hLab : A.1=B.1 := hAgree.1
  have hWordA : List.Forall₂ (AlphabetNameEq D x y) A.2 B.2 := hAgree.2
  refine ⟨A.2,B.2,[A.1.length,A.2.length,I.length,0]++A.1,hWordA.length_eq,
    I.map (E.read r),J.map (E.read r),hx,hy,fun m=>?_⟩
  have bₓ : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x (m,I,[]) := by
    exact ⟨List.nodup_nil,by simp [numberedLowerNames],by simpa [numberedUpperNames] using hI⟩
  have bᵧ : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) y (m,J,[]) := by
    exact ⟨List.nodup_nil,by simp [numberedLowerNames],by simpa [numberedUpperNames] using hJ⟩
  obtain ⟨i,hi,hBi⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x px _ bₓ
  obtain ⟨j,hj,hBj⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h y py _ bᵧ
  obtain ⟨hiB,hiL,hiW⟩ := printedCatalogueSuccessor_body_render S hc E r s hs hlt p h x px i m I hi hBi
  obtain ⟨hjB,hjL,hjW⟩ := printedCatalogueSuccessor_body_render S hc E r s hs hlt p h y py j m J hj hBj
  have hpa : parentEq (fun q : Before r=>vertexEq D (C x) (C y) q.1) p i j := by
    cases p with
    | none => exact trivial
    | some q =>
      change q.parent i=px at hi
      change q.parent j=py at hj
      change vertexEq D (C x) (C y) q.rank.1 (q.parent i) (q.parent j)
      rw [hi,hj]
      exact hParent q rfl
  have hB : PrintedLiteralFieldsCorrespond D x y
      (printedLiteralSuccessorFields_at S hc E r s p x i) (printedLiteralSuccessorFields_at S hc E r s p y j) := by
    rw [hiB,hjB]
    exact ⟨rfl,hLab,hWordA,hWord,.nil⟩
  refine ⟨i,j,printedConcreteMasterCorpus_successor_reverse S hc tag E Q T r s hs hlt p h
    x y i j hP hPrior hRead hpa hB,hiL,?_ ,hiW,hjW⟩
  change (renderedPrintedOutput S hc E y r j).label=m::([A.1.length,A.2.length,I.length,0]++A.1)
  change (renderedPrintedOutput S hc E y r j).label=[m,B.1.length,B.2.length,J.length,0]++B.1 at hjL
  rw [hLab,hWordA.length_eq,hLen]
  exact hjL

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedAlignedWordCatalogue_succ
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def PrintedNumberedBodiesCorrespond {a : Ordinal.{u}} (D : DiagramSpec a)
    (E : PrintedAlphabetEnumerators D) (x y : Diagram D) (r s : Rank a)
    (A B : NumberedSuccessorBody) : Prop :=
  A.1=B.1 ∧
  List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j)) A.2.1 B.2.1 ∧
  List.Forall₂ (fun (p q : ℕ × ℕ × List ℕ) =>
    AlphabetNameEq D x y (E.read s p.1) (E.read s q.1) ∧ p.2.1=q.2.1 ∧
      List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j)) p.2.2 q.2.2) A.2.2 B.2.2

/-- Transplant an arbitrary, not just empty-triple, body. Canonical
occurrences are chosen independently on the receiving side; semantic
key injectivity is what preserves legality of the record. -/
theorem printedNumberedBodies_counterpart {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a)) (E : PrintedAlphabetEnumerators D)
    (x y : Diagram D) (r s : Rank a)
    (hR : ∀ e : PrintedAlphabetName D r, ∃ f, AlphabetNameEq D x y e f)
    (hS : ∀ e : PrintedAlphabetName D s, ∃ f, AlphabetNameEq D x y e f)
    (A : NumberedSuccessorBody)
    (hA : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x A) :
    ∃ B, LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) y B ∧
      PrintedNumberedBodiesCorrespond D E x y r s A B := by
  let pickR := fun j=>printedFirstNameIndex D L hc E y ((hR (E.read r j)).choose)
  let pickS := fun j=>printedFirstNameIndex D L hc E y ((hS (E.read s j)).choose)
  have canonical {t : Rank a} (hM : ∀ e : PrintedAlphabetName D t, ∃ f, AlphabetNameEq D x y e f)
      (j : ℕ) :
      let m := printedFirstNameIndex D L hc E y ((hM (E.read t j)).choose)
      firstAlphabetOccurrence D L hc (E.read t) y m=m ∧
      AlphabetNameEq D x y (E.read t j) (E.read t m) := by
    obtain ⟨hf,hE⟩ := printedFirstNameIndex_represents D L hc E y ((hM (E.read t j)).choose)
    exact ⟨hf,alphabetNameEq_trans D L hc ((hM (E.read t j)).choose_spec)
      (alphabetNameEq_symm D L hc hE)⟩
  let F := fun (q : ℕ × ℕ × List ℕ) => (pickS q.1,q.2.1,q.2.2.map pickR)
  let B := (A.1,A.2.1.map pickR,A.2.2.map F)
  have hWord (w : List ℕ) :
      List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j)) w (w.map pickR) := by
    induction w with
    | nil => exact .nil
    | cons i w ih => exact .cons ((canonical hR i).2) ih
  have hTrip (w : List (ℕ × ℕ × List ℕ)) :
      List.Forall₂ (fun (p q : ℕ × ℕ × List ℕ) =>
        AlphabetNameEq D x y (E.read s p.1) (E.read s q.1) ∧ p.2.1=q.2.1 ∧
        List.Forall₂ (fun i j=>AlphabetNameEq D x y (E.read r i) (E.read r j)) p.2.2 q.2.2) w (w.map F) := by
    induction w with
    | nil => exact .nil
    | cons t w ih => exact .cons ⟨(canonical hS t.1).2,rfl,hWord _⟩ ih
  refine ⟨B,?_ ,⟨rfl,hWord _,hTrip _⟩⟩
  have hKeys : numberedLowerNames B=(numberedLowerNames A).map pickS := by
    simp [B,numberedLowerNames,List.map_map,F,Function.comp_def]
  refine ⟨?_,?_,?_⟩
  · rw [hKeys]
    refine List.Nodup.map_on (fun i hi j hj he=>?_) hA.1
    have hx := (canonical hS i).2
    have hy := (canonical hS j).2
    change pickS i=pickS j at he
    change AlphabetNameEq D x y (E.read s i) (E.read s (pickS i)) at hx
    change AlphabetNameEq D x y (E.read s j) (E.read s (pickS j)) at hy
    rw [he] at hx
    have hEq := alphabetNameEq_trans D L hc hx (alphabetNameEq_symm D L hc hy)
    exact (hA.2.1 i hi).symm.trans (((firstAlphabetOccurrence_eq_iff D L hc (E.read s) x i j).mpr hEq).trans (hA.2.1 j hj))
  · intro i hi
    rw [hKeys] at hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact (canonical hS j).1
  · intro i hi
    change i∈A.2.1.map pickR ++ (A.2.2.map F).flatMap (fun q=>q.2.2) at hi
    rcases List.mem_append.mp hi with hi|hi
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact (canonical hR j).1
    · obtain ⟨q,hq,hI⟩ := List.mem_flatMap.mp hi
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
      change i∈p.2.2.map pickR at hI
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hI
      exact (canonical hR j).1

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedNumberedBodies_counterpart
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedNumberedBodyAt_legal {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) :
    LegalNumberedSuccessorBody (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x
      (printedNumberedBodyAt S hc E r s x i) := by
  have h : printedNumberedBodyAt S hc E r s x i ∈
      range (successorBodyRoster (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x) :=
    mem_range_self _
  rw [(successorBodyRoster_bijective (printedDiagramSpec S) L hc s r (E.read s) (E.read r) x).2] at h
  exact h

theorem printedLiteralSuccessorFields_at_with_parent {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (p : Option (ParentSpec r)) (x : Diagram (printedDiagramSpec S))
    (parent i : ℕ) (h : printedHasParent (D:=printedDiagramSpec S) p parent i) :
    let B := printedNumberedBodyAt S hc E r s x i
    let P := printedCatalogueParentData S hc E r p x parent
    printedLiteralSuccessorFields_at S hc E r s p x i =
      (B.1,P.1,P.2,B.2.1.map (E.read r),B.2.2.map (fun t => (E.read s t.1,t.2.1,t.2.2.map (E.read r)))) := by
  cases p with
  | none => rfl
  | some q =>
    change q.parent i=parent at h
    simp only [printedLiteralSuccessorFields_at,printedNumberedBodyAt,printedCatalogueParentData,h]

theorem printedNumberedBodies_correspond_literal {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (p : Option (ParentSpec r)) (x y : Diagram (printedDiagramSpec S))
    (px py i j : ℕ)
    (hx : printedHasParent (D:=printedDiagramSpec S) p px i)
    (hy : printedHasParent (D:=printedDiagramSpec S) p py j)
    (hp : let A := printedCatalogueParentData S hc E r p x px
      let B := printedCatalogueParentData S hc E r p y py
      A.1=B.1 ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.2 B.2)
    (hB : PrintedNumberedBodiesCorrespond (printedDiagramSpec S) E x y r s
      (printedNumberedBodyAt S hc E r s x i) (printedNumberedBodyAt S hc E r s y j)) :
    PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
      (printedLiteralSuccessorFields_at S hc E r s p x i)
      (printedLiteralSuccessorFields_at S hc E r s p y j) := by
  rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x px i hx,
    printedLiteralSuccessorFields_at_with_parent S hc E r s p y py j hy]
  refine ⟨hB.1,hp.1,hp.2,?_ ,?_⟩
  · exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr hB.2.1)
  · apply List.forall₂_map_left_iff.mpr
    apply List.forall₂_map_right_iff.mpr
    refine hB.2.2.imp (fun a b ⟨h₁,h₂,h₃⟩=>?_ )
    exact ⟨h₁,h₂,List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr h₃)⟩

/-- Actual arbitrary successor records transplant across equal input
rosters, under a nominated paired earlier parent. This includes old
records with nonempty ordered triples and arbitrary canonical
substitution of repeated input letters. -/
theorem printedConcreteMasterCorpus_successor_transplant {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hR : rosterEq (printedDiagramSpec S) x y r)
    (hPrior : Prefix (printedDiagramSpec S) r.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (hRead : ∀ t : Rank a, t.1<r.1 → ∀ i j, vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      let A := renderedPrintedOutput S hc E x t i
      let B := renderedPrintedOutput S hc E y t j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (px py i : ℕ) (hi : printedHasParent (D:=printedDiagramSpec S) p px i)
    (hParent : ∀ q, p=some q →
      vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) q.rank.1 px py) :
    ∃ j, printedHasParent (D:=printedDiagramSpec S) p py j ∧
      vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) r i j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let A := printedNumberedBodyAt S hc E r s x i
  have hA : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x A :=
    printedNumberedBodyAt_legal S hc E r s x i
  obtain ⟨B,hB,hW⟩ := printedNumberedBodies_counterpart D L hc E x y r s
    ((printedBothNameCounterparts_before_or_at D L hc hP).mpr hR).1
    (printedNameCounterpart_below_prefix D hP hlt) A hA
  obtain ⟨j,hj,hJ⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h y py B hB
  have hCorrespond : PrintedNumberedBodiesCorrespond D E x y r s A (printedNumberedBodyAt S hc E r s y j) :=
    hJ ▸ hW
  have hPar := printedCatalogueParentData_semantic S hc E r p x y px py
    (fun q hq=>hRead q.rank.1 q.rank.2 px py (hParent q hq))
  have hBody := printedNumberedBodies_correspond_literal S hc E r s p x y px py i j hi hj hPar hCorrespond
  have he : parentEq (fun q : Before r=>vertexEq D (C x) (C y) q.1) p i j := by
    cases p with
    | none => exact trivial
    | some q =>
      change q.parent i=px at hi
      change q.parent j=py at hj
      change vertexEq D (C x) (C y) q.rank.1 (q.parent i) (q.parent j)
      rw [hi,hj]
      exact hParent q rfl
  exact ⟨j,hj,printedConcreteMasterCorpus_successor_reverse S hc tag E Q T r s hs hlt p h
    x y i j hP (hPrior s hlt) (hRead s hlt) he hBody⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_successor_transplant
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

def printedRenderLiteralSuccessor {a : Ordinal.{u}} {D : DiagramSpec a} {r s : Rank a}
    (h : printedAllowsMarker D r s) (b : PrintedLiteralSuccessorFields D r s) :
    PrintedRenderedOutput D r :=
  ⟨[b.1,b.2.1.length,b.2.2.1.length,b.2.2.2.1.length,b.2.2.2.2.length] ++
    b.2.1 ++ b.2.2.2.2.flatMap (fun t=>[t.2.1,t.2.2.length]),
   b.2.2.1 ++ b.2.2.2.1 ++ b.2.2.2.2.flatMap (fun t=>.marker h t.1::t.2.2)⟩

theorem renderedPrintedOutput_exact_successor_fields {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (hs' : printedAllowsMarker (printedDiagramSpec S) r s)
    (x : Diagram (printedDiagramSpec S)) (i : ℕ) :
    renderedPrintedOutput S hc E x r i =
      printedRenderLiteralSuccessor hs' (printedLiteralSuccessorFields_at S hc E r s p x i) := by
  rw [renderedPrintedOutput_successor_data S hc E r s hs hlt p h x i]
  cases p <;> simp [printedRenderLiteralSuccessor,printedLiteralSuccessorFields_at,printedNumberedBodyAt,
    renderPrintedSuccessor,List.flatMap_map,Function.comp_def]

theorem printedRenderLiteralSuccessor_semantic {a : Ordinal.{u}} {D : DiagramSpec a}
    {r s : Rank a} (h : printedAllowsMarker D r s) (x y : Diagram D)
    (b c : PrintedLiteralSuccessorFields D r s)
    (hC : PrintedLiteralFieldsCorrespond D x y b c) :
    let A := printedRenderLiteralSuccessor h b
    let B := printedRenderLiteralSuccessor h c
    A.label=B.label ∧ List.Forall₂ (AlphabetNameEq D x y) A.word B.word := by
  obtain ⟨hm,hl,hp,hma,ht⟩ := hC
  have hTags {U V : List (PrintedUpperFieldTriples D r s)}
      (h : List.Forall₂ (PrintedLiteralTriplesCorrespond D x y) U V) :
      U.flatMap (fun t=>[t.2.1,t.2.2.length])=V.flatMap (fun t=>[t.2.1,t.2.2.length]) := by
    induction h with
    | nil => rfl
    | cons e _ ih =>
      have hL := e.2.2.length_eq
      simp only [List.flatMap_cons,e.2.1,hL,ih]
  have hWords {U V : List (PrintedUpperFieldTriples D r s)}
      (h' : List.Forall₂ (PrintedLiteralTriplesCorrespond D x y) U V) :
      List.Forall₂ (AlphabetNameEq D x y) (U.flatMap (fun t=>.marker h t.1::t.2.2))
        (V.flatMap (fun t=>.marker h t.1::t.2.2)) := by
    induction h' with
    | nil => exact .nil
    | cons e _ ih =>
      exact printedForall₂_append (.cons ((alphabetNameEq_marker_iff D x y h h _ _).mpr e.1) e.2.2) ih
  refine ⟨?_,printedForall₂_append (printedForall₂_append hp hma) (hWords ht)⟩
  change [b.1,b.2.1.length,b.2.2.1.length,b.2.2.2.1.length,b.2.2.2.2.length] ++
    b.2.1 ++ b.2.2.2.2.flatMap (fun t=>[t.2.1,t.2.2.length]) =
    [c.1,c.2.1.length,c.2.2.1.length,c.2.2.2.1.length,c.2.2.2.2.length] ++
    c.2.1 ++ c.2.2.2.2.flatMap (fun t=>[t.2.1,t.2.2.length])
  rw [hm,hl,hp.length_eq,hma.length_eq,ht.length_eq,hTags ht]

theorem printedConcreteMasterCorpus_successor_readback {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r s : Rank a)
    (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (he : PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
      (printedLiteralSuccessorFields_at S hc E r s p x i)
      (printedLiteralSuccessorFields_at S hc E r s p y j)) :
    let A := renderedPrintedOutput S hc E x r i
    let B := renderedPrintedOutput S hc E y r j
    A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word := by
  have hs' : printedAllowsMarker (printedDiagramSpec S) r s := by rw [printedAllowsMarker,h]
  dsimp only
  rw [renderedPrintedOutput_exact_successor_fields S hc E r s hs hlt p h hs' x i,
    renderedPrintedOutput_exact_successor_fields S hc E r s hs hlt p h hs' y j]
  exact printedRenderLiteralSuccessor_semantic hs' x y _ _ he

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_successor_readback
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Inside a limit branch, the physical target pair has no parent at
depth zero; at later depths the actual scheduled parent is exactly
the previous prefix vertex. Recursive ladder proofs need no supplied
family of successor parent identifications. -/
theorem printedLimitRung_parentEq {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (u v : ℕ→ℕ) (n : ℕ)
    (hPrev : ∀ m, n=m+1 → vertexEq (printedDiagramSpec S) x y (scheduleLadder L r hr m).1
      (prefixRead m (S.words r m) u) (prefixRead m (S.words r m) v)) :
    let t := (scheduleLadder L r hr n).1
    parentEq (fun q : Before t => vertexEq (printedDiagramSpec S) x y q.1)
      (scheduleNode S t).parent (prefixRead n (S.words r n) u) (prefixRead n (S.words r n) v) := by
  cases n with
  | zero =>
    dsimp only
    rw [scheduleNode_limitZero S r hr]
    exact trivial
  | succ m =>
    dsimp only
    obtain ⟨hm,hN⟩ := scheduleNode_limitLater S r hr m
    rw [hN]
    change vertexEq (printedDiagramSpec S) x y (scheduleLadder L r hr m).1
      ((S.words r m) (Fin.init ((S.words r (m+1)).symm (prefixRead (m+1) (S.words r (m+1)) u))))
      ((S.words r m) (Fin.init ((S.words r (m+1)).symm (prefixRead (m+1) (S.words r (m+1)) v))))
    simp only [prefixRead,Equiv.symm_apply_apply]
    exact hPrev m rfl

theorem printedMasterCorpus_limit_earlier_reverse {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hPrior : Prefix (printedDiagramSpec S) r.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (hRead : ∀ t : Rank a, t.1<r.1 → ∀ i j, vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      let A := renderedPrintedOutput S hc E x t i
      let B := renderedPrintedOutput S hc E y t j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∀ (n : ℕ) (u v : ℕ→ℕ), let t := (scheduleLadder L r hr n).1
      let p := prefixRead n (S.words r n) u
      let q := prefixRead n (S.words r n) v
      let A := printedCorpusRungBody S hc E r hr x n p
      let B := printedCorpusRungBody S hc E r hr y n q
      (∀ m, n=m+1 → vertexEq D (C x) (C y) (scheduleLadder L r hr m).1
        (prefixRead m (S.words r m) u) (prefixRead m (S.words r m) v)) →
      A.1=B.1 → A.2.2=[] → B.2.2=[] →
      List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read t l) (E.read t k)) A.2.1 B.2.1 →
      vertexEq D (C x) (C y) t p q := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  dsimp only
  intro n u v hPrev hM hU hV hWords
  let t := (scheduleLadder L r hr n).1
  let s := (actualAddressRung_predecessor S r hr n).1
  let hn := (actualAddressRung_predecessor S r hr n).2
  let p := (scheduleNode S t).parent
  let i := prefixRead n (S.words r n) u
  let j := prefixRead n (S.words r n) v
  let A := printedNumberedBodyAt S hc E t s x i
  let B := printedNumberedBodyAt S hc E t s y j
  let px := (p.map (fun q=>q.parent i)).getD 0
  let py := (p.map (fun q=>q.parent j)).getD 0
  have hT : t.1<r.1 := (scheduleLadder L r hr n).2
  have hrung : ∃ hs : s.1+1=t.1, D.shape t=.successor ⟨s,hn⟩ hs p :=
    (actualAddressRung_has_successor S r hr n).choose_spec
  obtain ⟨hs,hshape⟩ := hrung
  have hParent : parentEq (fun q : Before t => vertexEq D (C x) (C y) q.1) p i j :=
    printedLimitRung_parentEq S r hr (C x) (C y) u v n hPrev
  have hParentRead (q : ParentSpec t) (hq : p=some q) :
      let A := renderedPrintedOutput S hc E x q.rank.1 px
      let B := renderedPrintedOutput S hc E y q.rank.1 py
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq D x y) A.word B.word := by
    have H : vertexEq D (C x) (C y) q.rank.1 (q.parent i) (q.parent j) := by
      rw [hq] at hParent
      exact hParent
    simpa only [px,py,hq,Option.map_some,Option.getD_some] using
      hRead q.rank.1 (q.rank.2.trans hT) (q.parent i) (q.parent j) H
  have hx : printedHasParent (D:=D) p px i := by
    cases hp : p with
    | none => trivial
    | some q => simp [px,hp,printedHasParent]
  have hy : printedHasParent (D:=D) p py j := by
    cases hp : p with
    | none => trivial
    | some q => simp [py,hp,printedHasParent]
  have hBody : PrintedNumberedBodiesCorrespond D E x y t s A B := by
    change A.2.2=[] at hU
    change B.2.2=[] at hV
    refine ⟨hM,hWords,?_⟩
    rw [hU,hV]
    exact .nil
  have hFields := printedNumberedBodies_correspond_literal S hc E t s p x y px py i j hx hy
    (printedCatalogueParentData_semantic S hc E t p x y px py hParentRead) hBody
  exact printedConcreteMasterCorpus_successor_reverse S hc tag E Q T t s hs hn p hshape x y i j
    (fun q hq=>hP q (hq.trans hT)) (hPrior s (hn.trans hT)) (hRead s (hn.trans hT)) hParent hFields

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedMasterCorpus_limit_earlier_reverse
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedPathFromCoherentNodeIndices {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (hr : IsSuccLimit r.1) (f : ℕ→ℕ)
    (hf : ∀ n, Fin.init ((S.words r (n+1)).symm (f (n+1)))=(S.words r n).symm (f n)) :
    ∃ u : ℕ→ℕ, ∀ n, prefixRead n (S.words r n) u=f n := by
  let u := fun n => (S.words r n).symm (f n) (Fin.last n)
  refine ⟨u,?_⟩
  intro n
  apply (S.words r n).symm.injective
  simp only [prefixRead,Equiv.symm_apply_apply]
  induction n with
  | zero =>
    funext k
    have hk : k=Fin.last 0 := by
      apply Fin.ext
      have he := k.2
      simp only [Fin.val_last]
      omega
    subst k
    rfl
  | succ n ih =>
    funext k
    refine Fin.lastCases (motive:=fun k=>u k.1=(S.words r (n+1)).symm (f (n+1)) k) rfl (fun k=>?_ ) k
    have e₀ := congrFun ih k
    have e₁ := congrFun (hf n) k
    exact e₀.trans e₁.symm

set_option maxHeartbeats 1200000 in
/-- The old path of an arbitrary limit record can be transplanted
along its whole scheduled tree. Every next chosen vertex is selected
under the already matched parent, never an independent index choice. -/
theorem printedMasterCorpus_oldPath_transplant {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1) (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hPrior : Prefix (printedDiagramSpec S) r.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (hRead : ∀ t : Rank a, t.1<r.1 → ∀ i j, vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      let A := renderedPrintedOutput S hc E x t i
      let B := renderedPrintedOutput S hc E y t j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (u : ℕ→ℕ) :
    ∃ v : ℕ→ℕ, ∀ n, vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y)
      (scheduleLadder L r hr n).1 (prefixRead n (S.words r n) u) (prefixRead n (S.words r n) v) := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let t := fun n=> (scheduleLadder L r hr n).1
  let P := fun n=> prefixRead n (S.words r n) u
  let G := fun n => {j : ℕ // vertexEq D (C x) (C y) (t n) (P n) j}
  have hT (n : ℕ) : (t n).1<r.1 := (scheduleLadder L r hr n).2
  have hTr (n : ℕ) : ∃ j,
      vertexEq D (C x) (C y) (t n) (P n) j := (hPrior (t n) (hT n)).1 (P n)
  obtain ⟨j₀,h₀⟩ := hTr 0
  let g₀ : G 0 := ⟨j₀,h₀⟩
  have step (n : ℕ) (old : G n) : ∃ new : G (n+1),
      Fin.init ((S.words r (n+1)).symm new.1)=(S.words r n).symm old.1 := by
    obtain ⟨s,hs,Hshape⟩ := actualAddressRung_has_successor S r hr (n+1)
    obtain ⟨hn,hn'⟩ := scheduleNode_limitLater S r hr n
    let q : ParentSpec (t (n+1)) :=
      ⟨⟨t n,hn⟩,fun j=>(S.words r n) (Fin.init ((S.words r (n+1)).symm j))⟩
    have hq : (scheduleNode S (t (n+1))).parent=some q := by rw [hn']; rfl
    have hshape : D.shape (t (n+1))=.successor s hs (some q) := by
      change scheduleShape S (t (n+1))=_
      rw [←hq]
      exact Hshape
    have hp : printedHasParent (D:=D) (some q) (P n) (P (n+1)) := by
      change q.parent (P (n+1))=P n
      simp only [q,P,prefixRead,Equiv.symm_apply_apply]
      rfl
    let H := fun m (hm : m.1 < (t (n+1)).1) => hP m (hm.trans (hT (n+1)))
    let H' := fun m (hm : m.1 < (t (n+1)).1) => hPrior m (hm.trans (hT (n+1)))
    obtain ⟨j,hj,Hj⟩ := printedConcreteMasterCorpus_successor_transplant S hc tag E Q T
      (t (n+1)) s.1 hs s.2 (some q) hshape x y H (hP (t (n+1)) (hT (n+1))) H'
      (fun m hm=>hRead m (hm.trans (hT (n+1)))) (P n) old.1 (P (n+1)) hp
      (by intro q' eq; have e := Option.some.inj eq; subst q'; exact old.2)
    refine ⟨⟨j,Hj⟩,?_⟩
    change q.parent j=old.1 at hj
    apply (S.words r n).injective
    rw [Equiv.apply_symm_apply]
    exact hj
  let g : ∀ n, G n := Nat.rec g₀ (fun n old => (step n old).choose)
  let j := fun n => (g n).1
  have H (n : ℕ) : Fin.init ((S.words r (n+1)).symm (j (n+1)))=(S.words r n).symm (j n) :=
    (step n (g n)).choose_spec
  obtain ⟨v,hv⟩ := printedPathFromCoherentNodeIndices S r hr j H
  refine ⟨v,fun n=>?_ ⟩
  rw [hv]
  exact (g n).2

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedMasterCorpus_oldPath_transplant
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedBaseCorpus_vertex_readback {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hE : vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j) :
    let A := renderedPrintedOutput S hc E x r i
    let B := renderedPrintedOutput S hc E y r j
    A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  have H := (vertexEq_shapeCast D (C x) (C y) r _ h i j).mp hE
  change Eq.mp (congrArg Shape.Entry h) (C x r i)=Eq.mp (congrArg Shape.Entry h) (C y r j) at H
  rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h x i,
    printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h y j] at H
  obtain ⟨hm,hw⟩ := (printedBottomBodyReal_complete S E Q r hr h x y _ _).mp H
  dsimp only
  rw [renderedPrintedOutput_base_data S hc E r hr h x i,renderedPrintedOutput_base_data S hc E r hr h y j]
  have hLen := hw.length_eq
  simp only [List.length_map] at hLen
  change [_,_]=[_,_] ∧ _
  rw [hm,hLen]
  exact ⟨rfl,hw⟩

theorem printedLimitBody_readback {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hRead : ∀ n : ℕ, ∀ hn : n <
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i).1.length,
      ∀ hn' : n < (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) y j).1.length,
      let D := printedDiagramSpec S
      let p := (printedWordBodyRoster D L hc (E.read r) (List ℕ) x i).1
      let q := (printedWordBodyRoster D L hc (E.read r) (List ℕ) y j).1
      let A := renderedPrintedOutput S hc E x (scheduleLadder L r hr n).1
        (renderedFinitePrefixNode p ⟨n,hn⟩ (S.words r))
      let B := renderedPrintedOutput S hc E y (scheduleLadder L r hr n).1
        (renderedFinitePrefixNode q ⟨n,hn'⟩ (S.words r))
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq D x y) A.word B.word)
    (hB : let D := printedDiagramSpec S
      let b := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
      let c := printedWordBodyRoster D L hc (E.read r) (List ℕ) y j
      b.1.length=c.1.length ∧ b.2.1=c.2.1 ∧
      List.Forall₂ (fun p q=>AlphabetNameEq D x y (E.read r p) (E.read r q)) b.2.2 c.2.2) :
    let A := renderedPrintedOutput S hc E x r i
    let B := renderedPrintedOutput S hc E y r j
    A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word := by
  let D := printedDiagramSpec S
  let b := printedWordBodyRoster D L hc (E.read r) (List ℕ) x i
  let c := printedWordBodyRoster D L hc (E.read r) (List ℕ) y j
  let A := fun n : Fin b.1.length => renderedPrintedOutput S hc E x (scheduleLadder L r hr n.1).1
    (renderedFinitePrefixNode b.1 n (S.words r))
  let B := fun n : Fin c.1.length => renderedPrintedOutput S hc E y (scheduleLadder L r hr n.1).1
    (renderedFinitePrefixNode c.1 n (S.words r))
  let W₁ := fun n : Fin b.1.length => (A n).word.map
    (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r (scheduleLadder L r hr n.1).2.le)
  let W₂ := fun n : Fin c.1.length => (B n).word.map
    (fun e=>printedNameLift D (scheduleLadder L r hr n.1).1 e r (scheduleLadder L r hr n.1).2.le)
  obtain ⟨hl,hm,hW⟩ := hB
  change b.1.length=c.1.length at hl
  change b.2.1=c.2.1 at hm
  have hwLen := hW.length_eq
  have hLL : (List.ofFn (fun n=>(A n).label))=(List.ofFn (fun n=>(B n).label)) := by
    refine List.ext_get_iff.mpr ⟨by simpa only [List.length_ofFn] using hl,fun n hn hn' => ?_⟩
    simpa only [List.get_eq_getElem,List.getElem_ofFn,A,B] using
      (hRead n (by simpa only [List.length_ofFn] using hn) (by simpa only [List.length_ofFn] using hn')).1
  have lifts (n : ℕ) {p q : List (PrintedAlphabetName D (scheduleLadder L r hr n).1)}
      (hPQ : List.Forall₂ (AlphabetNameEq D x y) p q) :
      let f := fun e=>printedNameLift D (scheduleLadder L r hr n).1 e r (scheduleLadder L r hr n).2.le
      List.Forall₂ (AlphabetNameEq D x y) (p.map f) (q.map f) := by
    dsimp only
    rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
    exact hPQ.imp (fun a b h=> (printedNameLift_preserves_reflects D x y _ _ _ a b).mpr h)
  have hLW : List.Forall₂ (List.Forall₂ (AlphabetNameEq D x y)) (List.ofFn W₁) (List.ofFn W₂) := by
    refine List.forall₂_iff_get.mpr ⟨by simpa only [List.length_ofFn] using hl,fun n hn hn' =>?_⟩
    simpa only [List.get_eq_getElem,List.getElem_ofFn,W₁,W₂,A,B] using
      lifts n (hRead n (by simpa only [List.length_ofFn] using hn) (by simpa only [List.length_ofFn] using hn')).2
  have flatten {p q : List (List (PrintedAlphabetName D r))}
      (H : List.Forall₂ (List.Forall₂ (AlphabetNameEq D x y)) p q) :
      List.Forall₂ (AlphabetNameEq D x y) p.flatten q.flatten := by
    induction H with
    | nil => exact .nil
    | cons he _ ih => exact printedForall₂_append he ih
  dsimp only
  rw [renderedPrintedOutput_limit_data S hc E r hr x i,renderedPrintedOutput_limit_data S hc E r hr y j]
  change ([b.2.1,b.2.2.length,b.1.length] ++ (List.ofFn (fun n=>(A n).label)).flatMap (fun l=>l.length::l))
    = ([c.2.1,c.2.2.length,c.1.length] ++ (List.ofFn (fun n=>(B n).label)).flatMap (fun l=>l.length::l)) ∧
    List.Forall₂ (AlphabetNameEq D x y) ((List.ofFn W₁).flatten ++ b.2.2.map (E.read r))
      ((List.ofFn W₂).flatten ++ c.2.2.map (E.read r))
  have hh : [b.2.1,b.2.2.length,b.1.length]=[c.2.1,c.2.2.length,c.1.length] := by rw [hm,hwLen,hl]
  refine ⟨congrArg₂ List.append hh (congrArg (List.flatMap (fun l : List ℕ=>l.length::l)) hLL),
    printedForall₂_append (flatten hLW) ?_⟩
  exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr hW)

theorem printedFinitePrefixNode_eq_read {n : ℕ} (b : List ℕ) (h : n<b.length)
    (code : ∀ n, (Fin (n+1)→ℕ)≃ℕ) :
    renderedFinitePrefixNode b ⟨n,h⟩ code =
      prefixRead n (code n) (fun l=>b[l]?.getD 0) := by
  apply congrArg (code n)
  funext k
  have hk : k.1<b.length := lt_of_le_of_lt (Nat.le_of_lt_succ k.2) h
  simp [List.getElem?_eq_getElem hk]

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLimitBody_readback
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedMasterCorpus_limit_earlier_forward {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S))
    (hFields : ∀ (t s : Rank a) (ht : t.1<r.1) (hs : s.1+1=t.1) (hlt : s.1<t.1)
      (p : Option (ParentSpec t)) (_ : (printedDiagramSpec S).shape t=.successor ⟨s,hlt⟩ hs p) (i j : ℕ),
      vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
        (printedLiteralSuccessorFields_at S hc E t s p x i) (printedLiteralSuccessorFields_at S hc E t s p y j)) :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∀ n i j, let t := (scheduleLadder L r hr n).1
      vertexEq D (C x) (C y) t i j →
      let A := printedCorpusRungBody S hc E r hr x n i
      let B := printedCorpusRungBody S hc E r hr y n j
      A.1=B.1 ∧ List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read t l) (E.read t k)) A.2.1 B.2.1 := by
  let D := printedDiagramSpec S
  dsimp only
  intro n i j hv
  let t := (scheduleLadder L r hr n).1
  let s := (actualAddressRung_predecessor S r hr n).1
  let hn := (actualAddressRung_predecessor S r hr n).2
  let p := (scheduleNode S t).parent
  let px := (p.map (fun q=>q.parent i)).getD 0
  let py := (p.map (fun q=>q.parent j)).getD 0
  have hx : printedHasParent (D:=D) p px i := by
    cases hp : p with
    | none => trivial
    | some q => simp [px,hp,printedHasParent]
  have hy : printedHasParent (D:=D) p py j := by
    cases hp : p with
    | none => trivial
    | some q => simp [py,hp,printedHasParent]
  have hrung : ∃ hs : s.1+1=t.1, D.shape t=.successor ⟨s,hn⟩ hs p :=
    (actualAddressRung_has_successor S r hr n).choose_spec
  obtain ⟨hs,hh⟩ := hrung
  have hB := hFields t s (scheduleLadder L r hr n).2 hs hn p hh i j hv
  rw [printedLiteralSuccessorFields_at_with_parent S hc E t s p x px i hx,
    printedLiteralSuccessorFields_at_with_parent S hc E t s p y py j hy] at hB
  exact ⟨hB.1,List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp hB.2.2.2.1)⟩

set_option maxHeartbeats 1200000 in
/-- All physical limit records transplant at equal input ranks:
choose the old target branch with the correct earlier parents,
then append the actual same semantic finite message. -/
theorem printedConcreteMasterCorpus_limit_transplant {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) r.1 x y)
    (hR : rosterEq (printedDiagramSpec S) x y r)
    (hPrior : Prefix (printedDiagramSpec S) r.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (hRead : ∀ t : Rank a, t.1<r.1 → ∀ i j, vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      let A := renderedPrintedOutput S hc E x t i
      let B := renderedPrintedOutput S hc E y t j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (i : ℕ) :
    ∃ j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  let g := printedWordBodyRoster D L hc (E.read r) (List ℕ) y
  let b := f i
  let u : ℕ→ℕ := fun n=>b.1[n]?.getD 0
  obtain ⟨v,hv⟩ := printedMasterCorpus_oldPath_transplant S hc tag E Q T r hr x y hP hPrior hRead u
  let p := List.ofFn (fun n : Fin b.1.length=>v n.1)
  have hp : p.length=b.1.length := List.length_ofFn
  have hMate := ((printedBothNameCounterparts_before_or_at D L hc hP).mpr hR).1
  obtain ⟨W,hW,hWord⟩ := printedRosterWord_counterpart D L hc E x y b.2.2 (fun _ _=>hMate _)
  let c : NumberedWordBody (List ℕ) := (p,b.2.1,W)
  have hcR : c∈range g := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) y).2]
    exact hW
  obtain ⟨j,hj⟩ := hcR
  refine ⟨j,printedConcreteMasterCorpus_limit_reverse S hc tag E Q T r hr x y i j
    (printedMasterCorpus_limit_earlier_reverse S hc tag E Q T r hr x y hP hPrior hRead) ?_⟩
  have hl : b.1.length=(g j).1.length := by rw [hj]; exact hp.symm
  have hm : b.2.1=(g j).2.1 := (congrArg (fun d : NumberedWordBody (List ℕ)=>d.2.1) hj).symm
  refine ⟨hl,hm,?_ ,fun n hn hn' => ?_⟩
  · change List.Forall₂ (fun l k=>AlphabetNameEq D x y (E.read r l) (E.read r k)) b.2.2 (g j).2.2
    rw [hj]
    exact List.forall₂_map_right_iff.mp (List.forall₂_map_left_iff.mp hWord)
  · change vertexEq D (C x) (C y) (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) u) (prefixRead n (S.words r n) (fun l=>(g j).1[l]?.getD 0))
    have hpv : prefixRead n (S.words r n) (fun l=>(g j).1[l]?.getD 0) =
        prefixRead n (S.words r n) v := by
      rw [hj]
      apply printedRawLimitPrefix_agrees p v (hp.symm ▸ hn)
      intro l hl'
      exact (List.getElem_ofFn hl').symm
    rw [hpv]
    exact hv n

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedMasterCorpus_limit_earlier_forward
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_limit_transplant
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedSuccessorRoster_left {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (hP : Prefix (printedDiagramSpec S) r.1 x y) (hR : rosterEq (printedDiagramSpec S) x y r)
    (hPrior : Prefix (printedDiagramSpec S) r.1 (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y))
    (hRead : ∀ t : Rank a, t.1<r.1 → ∀ i j, vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      let A := renderedPrintedOutput S hc E x t i
      let B := renderedPrintedOutput S hc E y t j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (i : ℕ) : ∃ j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  obtain ⟨px,py,hP₀,hPa⟩ : ∃ px py, printedHasParent (D:=D) p px i ∧
      ∀ q, p=some q → vertexEq D (C x) (C y) q.rank.1 px py := by
    cases p with
    | none => exact ⟨0,0,trivial,by intro q h; cases h⟩
    | some q =>
      obtain ⟨py,hpy⟩ := (hPrior q.rank.1 q.rank.2).1 (q.parent i)
      exact ⟨q.parent i,py,rfl,by intro u h; cases h; exact hpy⟩
  obtain ⟨j,_,hJ⟩ := printedConcreteMasterCorpus_successor_transplant S hc tag E Q T
    r s hs hlt p h x y hP hR hPrior hRead px py i hP₀ hPa
  exact ⟨j,hJ⟩

theorem printedOneName_from_word {a : Ordinal.{u}} (D : DiagramSpec a)
    (L : LadderSystem.{u}) (hc : Countable (Rank a))
    (E : PrintedAlphabetEnumerators D) {r : Rank a} (x y : Diagram D)
    (e : PrintedAlphabetName D r) (W : List (PrintedAlphabetName D r))
    (h : List.Forall₂ (AlphabetNameEq D x y) [E.read r (printedFirstNameIndex D L hc E x e)] W) :
    ∃ f, AlphabetNameEq D x y e f := by
  obtain ⟨_,he⟩ := printedFirstNameIndex_represents D L hc E x e
  cases h with
  | cons hE _ =>
    exact ⟨_,alphabetNameEq_trans D L hc (alphabetNameEq_symm D L hc he) hE⟩

theorem printedSuccessorRoster_reflectLeft {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r))
    (h : (printedDiagramSpec S).shape r=.successor ⟨s,hlt⟩ hs p)
    (x y : Diagram (printedDiagramSpec S))
    (hR : ∀ i, ∃ j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j)
    (hRead : ∀ i j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j →
      PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
        (printedLiteralSuccessorFields_at S hc E r s p x i) (printedLiteralSuccessorFields_at S hc E r s p y j))
    (e : PrintedAlphabetName (printedDiagramSpec S) r) :
    ∃ f, AlphabetNameEq (printedDiagramSpec S) x y e f := by
  let D := printedDiagramSpec S
  let k := printedFirstNameIndex D L hc E x e
  let A : NumberedSuccessorBody := (0,[k],[])
  have hA : LegalNumberedSuccessorBody D L hc s r (E.read s) (E.read r) x A := by
    refine ⟨List.nodup_nil,by simp [A,numberedLowerNames],?_⟩
    simpa [A,numberedUpperNames] using (printedFirstNameIndex_represents D L hc E x e).1
  obtain ⟨i,hi,hI⟩ := printedNumberedBody_at_fixed_parent S hc E r s hs hlt p h x 0 A hA
  obtain ⟨j,hj⟩ := hR i
  have he := hRead i j hj
  rw [printedLiteralSuccessorFields_at_with_parent S hc E r s p x 0 i hi,hI] at he
  exact printedOneName_from_word D L hc E x y e _ he.2.2.2.1

theorem printedLimitRoster_reflectLeft {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S))
    (hR : ∀ i, ∃ j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j)
    (hRead : ∀ i j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j →
      List.Forall₂ (fun p q=>AlphabetNameEq (printedDiagramSpec S) x y (E.read r p) (E.read r q))
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) x i).2.2
        (printedWordBodyRoster (printedDiagramSpec S) L hc (E.read r) (List ℕ) y j).2.2)
    (e : PrintedAlphabetName (printedDiagramSpec S) r) :
    ∃ f, AlphabetNameEq (printedDiagramSpec S) x y e f := by
  let D := printedDiagramSpec S
  let b : NumberedWordBody (List ℕ) := ([],0,[printedFirstNameIndex D L hc E x e])
  let f := printedWordBodyRoster D L hc (E.read r) (List ℕ) x
  have hb : b∈range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) (List ℕ) x).2]
    simpa [b,LegalNumberedWordBody] using (printedFirstNameIndex_represents D L hc E x e).1
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := hR i
  have hE := hRead i j hj
  change List.Forall₂ (fun p q=>AlphabetNameEq D x y (E.read r p) (E.read r q)) (f i).2.2 _ at hE
  rw [hi] at hE
  exact printedOneName_from_word D L hc E x y e _
    (List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr hE))

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedSuccessorRoster_reflectLeft
#print axioms InvariantsUniversality.Chapter4.Interval.printedLimitRoster_reflectLeft
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

theorem printedBaseRoster_left {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S)) (hR : rosterEq (printedDiagramSpec S) x y r)
    (i : ℕ) : ∃ j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  have h₀ : printedCorpusBottom S hc E Q r hr h x i ∈
      range (printedCorpusBottom S hc E Q r hr h y) :=
    ((printedCorpusBottom_range_iff S hc E Q r hr h x y).mpr hR).le (mem_range_self i)
  obtain ⟨j,hj⟩ := h₀
  refine ⟨j,(vertexEq_shapeCast D (C x) (C y) r _ h i j).mpr ?_⟩
  change Eq.mp (congrArg Shape.Entry h) (C x r i)=Eq.mp (congrArg Shape.Entry h) (C y r j)
  rw [printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h x i,
      printedConcreteMasterCorpus_base_read S hc tag E Q T r hr h y j]
  exact hj.symm

theorem printedBaseRoster_reflectLeft {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : r.1=0) (h : (printedDiagramSpec S).shape r=.base hr)
    (x y : Diagram (printedDiagramSpec S))
    (hR : ∀ i, ∃ j, vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j)
    (e : PrintedAlphabetName (printedDiagramSpec S) r) :
    ∃ f, AlphabetNameEq (printedDiagramSpec S) x y e f := by
  let D := printedDiagramSpec S
  let f := printedWordBodyRoster D L hc (E.read r) Unit x
  let b : NumberedWordBody Unit := ((),0,[printedFirstNameIndex D L hc E x e])
  have hb : b∈range f := by
    rw [(printedWordBodyRoster_bijective D L hc (E.read r) Unit x).2]
    simpa [LegalNumberedWordBody,b] using (printedFirstNameIndex_represents D L hc E x e).1
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := hR i
  have he := (printedBaseCorpus_vertex_readback S hc tag E Q T r hr h x y i j hj).2
  rw [renderedPrintedOutput_base_data S hc E r hr h x i] at he
  change List.Forall₂ (AlphabetNameEq D x y) ((f i).2.2.map (E.read r)) _ at he
  rw [hi] at he
  exact printedOneName_from_word D L hc E x y e _ he

theorem printedLimitRendered_readback {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (hr : IsSuccLimit r.1)
    (x y : Diagram (printedDiagramSpec S)) (i j : ℕ)
    (hRead : ∀ t : Rank a, t.1<r.1 → ∀ i j, vertexEq (printedDiagramSpec S)
      (printedConcreteMasterCorpus S hc tag E Q T x) (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      let A := renderedPrintedOutput S hc E x t i
      let B := renderedPrintedOutput S hc E y t j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word)
    (hFields : ∀ (t s : Rank a) (ht : t.1<r.1) (hs : s.1+1=t.1) (hlt : s.1<t.1)
      (p : Option (ParentSpec t)) (_ : (printedDiagramSpec S).shape t=.successor ⟨s,hlt⟩ hs p) (i j : ℕ),
      vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
        (printedConcreteMasterCorpus S hc tag E Q T y) t i j →
      PrintedLiteralFieldsCorrespond (printedDiagramSpec S) x y
        (printedLiteralSuccessorFields_at S hc E t s p x i) (printedLiteralSuccessorFields_at S hc E t s p y j))
    (he : vertexEq (printedDiagramSpec S) (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) r i j) :
    let A := renderedPrintedOutput S hc E x r i
    let B := renderedPrintedOutput S hc E y r j
    A.label=B.label ∧ List.Forall₂ (AlphabetNameEq (printedDiagramSpec S) x y) A.word B.word := by
  obtain ⟨hl,hm,hW,hOld⟩ := printedConcreteMasterCorpus_limit_forward S hc tag E Q T r hr x y i j
    (printedMasterCorpus_limit_earlier_forward S hc tag E Q T r hr x y hFields) he
  apply printedLimitBody_readback S hc E r hr x y i j ?_ ⟨hl,hm,hW⟩
  intro n hn hn'
  let D := printedDiagramSpec S
  let p := (printedWordBodyRoster D L hc (E.read r) (List ℕ) x i).1
  let q := (printedWordBodyRoster D L hc (E.read r) (List ℕ) y j).1
  let t := (scheduleLadder L r hr n).1
  have hH := hOld n hn hn'
  rw [←printedFinitePrefixNode_eq_read p hn (S.words r),←printedFinitePrefixNode_eq_read q hn' (S.words r)] at hH
  exact hRead t (scheduleLadder L r hr n).2 _ _ hH

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedLimitRendered_readback
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

structure PrintedCorpusRankInterface {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (r : Rank a) (x y : Diagram (printedDiagramSpec S)) : Prop where
  readback :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∀ i j, vertexEq D (C x) (C y) r i j →
      let A := renderedPrintedOutput S hc E x r i
      let B := renderedPrintedOutput S hc E y r j
      A.label=B.label ∧ List.Forall₂ (AlphabetNameEq D x y) A.word B.word
  fields :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    ∀ (s : Rank a) (hs : s.1+1=r.1) (hlt : s.1<r.1) (p : Option (ParentSpec r)),
      D.shape r=.successor ⟨s,hlt⟩ hs p → ∀ i j, vertexEq D (C x) (C y) r i j →
        PrintedLiteralFieldsCorrespond D x y
          (printedLiteralSuccessorFields_at S hc E r s p x i)
          (printedLiteralSuccessorFields_at S hc E r s p y j)
  catalogue : PrintedAlignedWordCatalogue S hc tag E Q T r x y
  transfer :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    rosterEq D x y r → ∀ i, ∃ j, vertexEq D (C x) (C y) r i j
  reflect :
    let D := printedDiagramSpec S
    let C := printedConcreteMasterCorpus S hc tag E Q T
    (∀ i, ∃ j, vertexEq D (C x) (C y) r i j) →
      ∀ e : PrintedAlphabetName D r, ∃ f, AlphabetNameEq D x y e f

set_option maxHeartbeats 2200000 in
/-- One induction supplies both the actual readback and both
sides of roster preservation/reflection. At a limit, old paths
are transplanted along already matched parents. -/
theorem printedCorpusRankInterface_of_trials {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r ℓ (A B : PrintedRestrictionCode), A≠B → ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B) :
    ∀ (r : Rank a) (x y : Diagram (printedDiagramSpec S)), Prefix (printedDiagramSpec S) r.1 x y →
      PrintedCorpusRankInterface S hc tag E Q T r x y := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  intro r
  induction r using (InvImage.wf (fun q : Rank a=>q.1) wellFounded_lt).induction with
  | h r ih =>
    intro x y hp
    have hpSwap := (prefixEquivalence L hc D r.1).symm hp
    have hLower (t : Rank a) (ht : t.1<r.1) : PrintedCorpusRankInterface S hc tag E Q T t x y :=
      ih t ht x y (fun q hq=>hp q (hq.trans ht))
    have hEarlier : Prefix D r.1 (C x) (C y) := by
      intro t ht
      have hA : PrintedCorpusRankInterface S hc tag E Q T t y x :=
        ih t ht y x (fun q hq=>hpSwap q (hq.trans ht))
      have hQ := (readsFullRoster L hc D t).equivalence.symm (hp t ht)
      refine ⟨(hLower t ht).transfer (hp t ht),fun j=>?_⟩
      obtain ⟨i,hi⟩ := hA.transfer hQ j
      exact ⟨i,(readsFullVertex L hc D t).equivalence.symm (x:=(C y,j)) (y:=(C x,i)) hi⟩
    have hRead (t : Rank a) (ht : t.1<r.1) := (hLower t ht).readback
    have hFields (t : Rank a) (ht : t.1<r.1) := (hLower t ht).fields
    cases hshape : D.shape r with
    | base hr =>
      refine { readback := printedBaseCorpus_vertex_readback S hc tag E Q T r hr hshape x y
               fields := ?_
               catalogue := printedAlignedWordCatalogue_base S hc tag E Q T r hr hshape x y
               transfer := printedBaseRoster_left S hc tag E Q T r hr hshape x y
               reflect := printedBaseRoster_reflectLeft S hc tag E Q T r hr hshape x y }
      dsimp only
      intro s hs hlt p e
      have hFalse := hshape.symm.trans e
      cases hFalse
    | @successor s hs p =>
      have hField (i j : ℕ) (hV : vertexEq D (C x) (C y) r i j) :
          PrintedLiteralFieldsCorrespond D x y
            (printedLiteralSuccessorFields_at S hc E r s.1 p x i) (printedLiteralSuccessorFields_at S hc E r s.1 p y j) :=
        (printedConcreteMasterCorpus_successor_forward S hc tag E Q T r s.1 hs s.2 p hshape
          x y i j hp (hRead s.1 s.2) (hLower s.1 s.2).catalogue (hT r) hV).2
      refine ⟨fun i j hV=>printedConcreteMasterCorpus_successor_readback S hc E r s.1 hs s.2 p hshape
        x y i j (hField i j hV),?_ ,?_ ,
        (fun hR=>printedSuccessorRoster_left S hc tag E Q T r s.1 hs s.2 p hshape x y
          hp hR hEarlier hRead),
        fun hR=>printedSuccessorRoster_reflectLeft S hc tag E Q T r s.1 hs s.2 p hshape
          x y hR hField⟩
      · dsimp only
        intro s' hs' hlt' p' eq i j hV
        have e : Shape.successor s hs p = Shape.successor (⟨s',hlt'⟩ : Before r) hs' p' :=
          hshape.symm.trans eq
        cases e
        exact hField i j hV
      · obtain ⟨px,py,hP₀⟩ :
          ∃ px py, ∀ q, p=some q → vertexEq D (C x) (C y) q.rank.1 px py := by
          cases p with
          | none => exact ⟨0,0,by intro q hq; cases hq⟩
          | some q =>
            obtain ⟨j,hj⟩ := (hEarlier q.rank.1 q.rank.2).1 0
            exact ⟨0,j,by intro t ht; cases ht; exact hj⟩
        exact printedAlignedWordCatalogue_succ S hc tag E Q T r s.1 hs s.2 p hshape x y
          hp (hEarlier s.1 s.2) (hRead s.1 s.2) px py hP₀
          (fun q hq=>hRead q.rank.1 q.rank.2 px py (hP₀ q hq))
    | limit hr ladder code =>
      have hFields' : ∀ (t s : Rank a) (ht : t.1<r.1) (hs : s.1+1=t.1) (hlt : s.1<t.1)
          (p : Option (ParentSpec t)), D.shape t=.successor ⟨s,hlt⟩ hs p → ∀ i j,
          vertexEq D (C x) (C y) t i j → PrintedLiteralFieldsCorrespond D x y
            (printedLiteralSuccessorFields_at S hc E t s p x i) (printedLiteralSuccessorFields_at S hc E t s p y j) :=
        fun t s ht=>hFields t ht s
      refine { readback := fun i j he=>printedLimitRendered_readback S hc tag E Q T r hr x y i j
                  hRead hFields' he
               fields := ?_
               catalogue := printedAlignedWordCatalogue_limit S hc tag E Q T r hr x y
                  (printedMasterCorpus_limit_earlier_reverse S hc tag E Q T r hr x y hp hEarlier hRead)
               transfer := fun hR=>printedConcreteMasterCorpus_limit_transplant S hc tag E Q T r hr x y hp hR hEarlier hRead
               reflect := fun hR=>printedLimitRoster_reflectLeft S hc tag E Q T r hr x y hR
                  (fun i j he=>(printedConcreteMasterCorpus_limit_forward S hc tag E Q T r hr x y i j
                    (printedMasterCorpus_limit_earlier_forward S hc tag E Q T r hr x y hFields') he).2.2.1) }
      dsimp only
      intro s hs hlt p e
      have hFalse := hshape.symm.trans e
      cases hFalse

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedCorpusRankInterface_of_trials
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Ordinal Order
open scoped Classical
noncomputable section

/-- Exact all-raw/all-countable-height prefix preservation and
reflection of the concrete printed master corpus. The only table
fact here is its literal two-entry trial requirement; the stronger
collection of joint trials is used later for density of matchings. -/
theorem printedConcreteMasterCorpus_prefix_iff {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S))
    (Q : PrintedBottomWordCode) (T : Rank a→List ℕ→PrintedRestrictionCode→Bool)
    (hT : ∀ r ℓ (A B : PrintedRestrictionCode), A≠B → ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B)
    (j : Ordinal.{u}) (x y : Diagram (printedDiagramSpec S)) :
    Prefix (printedDiagramSpec S) j (printedConcreteMasterCorpus S hc tag E Q T x)
      (printedConcreteMasterCorpus S hc tag E Q T y) ↔ Prefix (printedDiagramSpec S) j x y := by
  let D := printedDiagramSpec S
  let C := printedConcreteMasterCorpus S hc tag E Q T
  have transfer (r : Rank a) (hPast : Prefix D r.1 x y) (hR : rosterEq D x y r) :
      rosterEq D (C x) (C y) r := by
    have A := printedCorpusRankInterface_of_trials S hc tag E Q T hT r x y hPast
    have B := printedCorpusRankInterface_of_trials S hc tag E Q T hT r y x
      ((prefixEquivalence L hc D r.1).symm hPast)
    refine ⟨A.transfer hR,fun j=>?_⟩
    obtain ⟨i,hi⟩ := B.transfer ((readsFullRoster L hc D r).equivalence.symm hR) j
    exact ⟨i,(readsFullVertex L hc D r).equivalence.symm (x:=(C y,j)) (y:=(C x,i)) hi⟩
  have reflect (r : Rank a) (hPast : Prefix D r.1 x y) (hR : rosterEq D (C x) (C y) r) :
      rosterEq D x y r := by
    have A := printedCorpusRankInterface_of_trials S hc tag E Q T hT r x y hPast
    have B := printedCorpusRankInterface_of_trials S hc tag E Q T hT r y x
      ((prefixEquivalence L hc D r.1).symm hPast)
    refine (printedBothNameCounterparts_before_or_at D L hc hPast).mp ⟨A.reflect hR.1,fun q=>?_⟩
    have hSwap := ((readsFullRoster L hc D r).equivalence.symm hR).1
    obtain ⟨p,hp⟩ := B.reflect hSwap q
    exact ⟨p,alphabetNameEq_symm D L hc hp⟩
  constructor
  · intro hC r
    induction r using (InvImage.wf (fun q : Rank a=>q.1) wellFounded_lt).induction with
    | h r ih =>
      intro hr
      apply reflect r (fun q hq=> ih q hq (hq.trans hr)) (hC r hr)
  · intro h r hr
    exact transfer r (fun q hq=>h q (hq.trans hr)) (h r hr)

/-- A single explicit table suffices for the semantic all-prefix
lemma. This assertion alone does NOT supply the stronger table
needed for the final dense reindexing proof. -/
theorem printedConcreteMasterCorpus_exists_allPrefix {L : LadderSystem.{u}} {a : Ordinal.{u}}
    (S : PrintedSchedule L a) (hc : Countable (Rank a)) (tag : Rank a↪ℕ)
    (E : PrintedAlphabetEnumerators (printedDiagramSpec S)) (Q : PrintedBottomWordCode) :
    ∃ C : Diagram (printedDiagramSpec S)→Diagram (printedDiagramSpec S),
      Measurable C ∧ ContinuousOn C (printedGenericDiagrams (printedDiagramSpec S)) ∧
      ∀ (j : Ordinal.{u}) x y, Prefix (printedDiagramSpec S) j (C x) (C y) ↔
        Prefix (printedDiagramSpec S) j x y := by
  let f : PrintedRestrictionCode→ℕ := Encodable.encode
  let T (_r : Rank a) (ℓ : List ℕ) (A : PrintedRestrictionCode) : Bool :=
    match ℓ with
    | [] => false
    | n::_ => decide (n=f A)
  have hT (r : Rank a) (ℓ : List ℕ) (A B : PrintedRestrictionCode) (hne : A≠B) :
      ∃ n, T r (n::ℓ) A≠T r (n::ℓ) B := by
    have e : f A≠f B := fun h=>hne (Encodable.encode_injective h)
    exact ⟨f A,by simp [T,e]⟩
  have hReg := printedConcreteMasterCorpus_regular S hc tag E Q T
  exact ⟨printedConcreteMasterCorpus S hc tag E Q T,hReg.1,hReg.2,
    printedConcreteMasterCorpus_prefix_iff S hc tag E Q T hT⟩

end
end InvariantsUniversality.Chapter4.Interval
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_prefix_iff
#print axioms InvariantsUniversality.Chapter4.Interval.printedConcreteMasterCorpus_exists_allPrefix