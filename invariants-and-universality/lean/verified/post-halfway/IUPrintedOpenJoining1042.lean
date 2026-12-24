import Mathlib.Data.Nat.Pairing
import Mathlib.Data.List.OfFn
import Mathlib.Topology.Clopen
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Data.Nat.Find
import JPCube
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.List.Induction
import Mathlib.Order.WellFounded
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic











universe u v
open scoped MeasureTheory


namespace InvariantsUniversality.OpenJoining1042.GuardedTrees
open Set
open scoped Classical

abbrev Address := List ℕ

def TreeStep (S : Set Address) (u w : Address) : Prop :=
  ∃ i : ℕ, u = w ++ [i] ∧ u ∈ S

theorem step_child {S : Set Address} (w : Address) (i : ℕ)
    (hi : w ++ [i] ∈ S) : TreeStep S (w ++ [i]) w := ⟨i, rfl, hi⟩

structure RootedTree where
  carrier : Set Address
  root : [] ∈ carrier
  parent : ∀ w i, w ++ [i] ∈ carrier → w ∈ carrier

def RootedTree.Valid (S : RootedTree) : Prop := Acc (TreeStep S.carrier) []

theorem accessible_live (S : RootedTree) (hS : S.Valid) (w : Address)
    (hw : w ∈ S.carrier) : Acc (TreeStep S.carrier) w := by
  induction w using List.reverseRecOn with
  | nil => exact hS
  | append_singleton w i ih =>
    exact (ih (S.parent w i hw)).inv (step_child w i hw)

section X
variable {X : Type*}

def MatchAt (S : RootedTree) (T : X → RootedTree) {w : Address}
    (h : Acc (TreeStep S.carrier) w) : X → Address → Prop :=
  h.recOn (motive := fun _ _ => X → Address → Prop) fun p _ rec x t =>
    t ∈ (T x).carrier ∧ ∀ i : ℕ, ∀ hi : p ++ [i] ∈ S.carrier,
      ∃ j : ℕ, rec (p ++ [i]) (step_child p i hi) x (t ++ [j])

theorem matchAt_iff (S : RootedTree) (T : X → RootedTree) {w : Address}
    (h : Acc (TreeStep S.carrier) w) (x : X) (t : Address) :
    MatchAt S T h x t ↔ t ∈ (T x).carrier ∧
      ∀ i : ℕ, ∀ hi : w ++ [i] ∈ S.carrier, ∃ j : ℕ,
        MatchAt S T (h.inv (step_child w i hi)) x (t ++ [j]) := by
  cases h
  rfl

theorem matchAt_borel [MeasurableSpace X] (S : RootedTree) (T : X → RootedTree)
    (hT : ∀ t : Address, MeasurableSet {x | t ∈ (T x).carrier})
    {w : Address} (h : Acc (TreeStep S.carrier) w) (t : Address) :
    MeasurableSet {x : X | MatchAt S T h x t} := by
  induction h generalizing t with
  | intro w h ih =>
      have he : {x : X | MatchAt S T (.intro w h) x t} =
          {x | t ∈ (T x).carrier} ∩ ⋂ (i : ℕ) (hi : w ++ [i] ∈ S.carrier),
            ⋃ j : ℕ, {x | MatchAt S T (h _ (step_child w i hi)) x (t ++ [j])} := by
        ext x
        simpa only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion] using
          matchAt_iff S T (.intro w h) x t
      rw [he]
      exact (hT t).inter (MeasurableSet.iInter fun i =>
        MeasurableSet.iInter fun hi => MeasurableSet.iUnion fun j =>
          ih _ (step_child w i hi) (t ++ [j]))

def Match (S : RootedTree) (hS : S.Valid) (T : X → RootedTree)
    (w t : Address) (x : X) : Prop :=
  ∃ hw : w ∈ S.carrier, MatchAt S T (accessible_live S hS w hw) x t

theorem match_iff (S : RootedTree) (hS : S.Valid) (T : X → RootedTree)
    {w t : Address} {x : X} (hw : w ∈ S.carrier) :
    Match S hS T w t x ↔ t ∈ (T x).carrier ∧
      ∀ i : ℕ, w ++ [i] ∈ S.carrier → ∃ j : ℕ, Match S hS T (w ++ [i]) (t ++ [j]) x := by
  constructor
  · rintro ⟨_,hm⟩
    obtain ⟨ht,hm⟩ := (matchAt_iff S T (accessible_live S hS w hw) x t).mp hm
    exact ⟨ht, fun i hi => (hm i hi).imp fun _ hj => ⟨hi,hj⟩⟩
  · rintro ⟨ht,hm⟩
    refine ⟨hw,(matchAt_iff S T (accessible_live S hS w hw) x t).mpr ⟨ht,?_⟩⟩
    intro i hi
    exact (hm i hi).imp fun _ hj => by
      obtain ⟨_,hj⟩ := hj
      exact hj

theorem match_borel [MeasurableSpace X] (S : RootedTree) (hS : S.Valid)
    (T : X → RootedTree) (hT : ∀ t : Address, MeasurableSet {x | t ∈ (T x).carrier})
    (w t : Address) : MeasurableSet {x : X | Match S hS T w t x} := by
  have he : {x : X | Match S hS T w t x} =
      ⋃ hw : w ∈ S.carrier, {x : X | MatchAt S T (accessible_live S hS w hw) x t} := by
    ext x
    simp [Match]
  rw [he]
  exact MeasurableSet.iUnion fun hw => matchAt_borel S T hT (accessible_live S hS w hw) t

noncomputable def firstNat (P : ℕ → Prop) : ℕ :=
  if h : ∃ i, P i then Nat.find h else 0

theorem firstNat_spec {P : ℕ → Prop} (h : ∃ i, P i) : P (firstNat P) := by
  rw [firstNat, dite_eq_left h]
  exact Nat.find_spec h

theorem firstNat_eq_iff (P : ℕ → Prop) (j : ℕ) :
    firstNat P = j ↔ (P j ∧ ∀ k < j, ¬ P k) ∨ ((∀ k, ¬ P k) ∧ j = 0) := by
  by_cases h : ∃ i, P i
  · rw [firstNat,dite_eq_left h,Nat.find_eq_iff]
    have hn : ¬ ∀ k, ¬ P k := fun hc => (not_exists.mpr hc) h
    simp [hn]
  · have hn : ∀ k, ¬ P k := not_exists.mp h
    rw [firstNat,dite_eq_right h]
    simp [hn,eq_comm]

theorem firstNat_fiber [MeasurableSpace X] (P : X → ℕ → Prop)
    (hP : ∀ j : ℕ, MeasurableSet {x | P x j}) (j : ℕ) :
    MeasurableSet {x : X | firstNat (P x) = j} := by
  have he : {x : X | firstNat (P x) = j} =
      ({x : X | P x j} ∩ ⋂ (k : ℕ) (_ : k < j), {x : X | P x k}ᶜ) ∪
        ((⋂ k : ℕ, {x : X | P x k}ᶜ) ∩ {x : X | j = 0}) := by
    ext x
    simpa only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff] using
      firstNat_eq_iff (P x) j
  rw [he]
  exact ((hP j).inter (MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun _ => (hP k).compl)).union
      ((MeasurableSet.iInter fun k => (hP k).compl).inter (MeasurableSet.const _))

def trace (next : X → Address → Address → ℕ → ℕ) (x : X) (w : Address) : Address :=
  w.reverseRecOn [] fun p i q => q ++ [next x p q i]

@[simp] theorem trace_root (next : X → Address → Address → ℕ → ℕ) (x : X) :
    trace next x [] = [] := by
  simp only [trace,List.reverseRecOn_nil]

@[simp] theorem trace_child (next : X → Address → Address → ℕ → ℕ) (x : X)
    (w : Address) (i : ℕ) :
    trace next x (w ++ [i]) = trace next x w ++ [next x w (trace next x w) i] := by
  simp only [trace,List.reverseRecOn_concat]

theorem trace_fiber [MeasurableSpace X] (next : X → Address → Address → ℕ → ℕ)
    (hn : ∀ p q i j, MeasurableSet {x : X | next x p q i = j}) (w q : Address) :
    MeasurableSet {x : X | trace next x w = q} := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    simpa only [trace_root] using (MeasurableSet.const (α := X) ([] = q))
  | append_singleton p i ih =>
    have he : {x : X | trace next x (p ++ [i]) = q} =
        ⋃ (r : Address) (j : ℕ) (_ : r ++ [j] = q),
          {x : X | trace next x p = r} ∩ {x : X | next x p r i = j} := by
      ext x
      simp only [trace_child, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      constructor
      · intro h
        exact ⟨trace next x p, next x p (trace next x p) i,h,rfl,rfl⟩
      · rintro ⟨r,j,h,hr,hj⟩
        rw [hr,hj,h]
    rw [he]
    exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun j =>
      MeasurableSet.iUnion fun _ => (ih r).inter (hn p r i j)

noncomputable def forward (S : RootedTree) (hS : S.Valid) (T : X → RootedTree) :
    X → Address → Address :=
  trace fun x p q i => firstNat fun j => Match S hS T (p ++ [i]) (q ++ [j]) x

def Missing (S : RootedTree) (hS : S.Valid) (T : X → RootedTree)
    (p q : Address) (x : X) (i : ℕ) : Prop :=
  p ++ [i] ∈ S.carrier ∧ ∀ j : ℕ, ¬ Match S hS T (p ++ [i]) (q ++ [j]) x

noncomputable def reverse (S : RootedTree) (hS : S.Valid) (T : X → RootedTree) :
    X → Address → Address :=
  trace fun x p q _ => firstNat fun j => Missing S hS T q p x j

theorem forward_fiber [MeasurableSpace X] (S : RootedTree) (hS : S.Valid)
    (T : X → RootedTree) (hT : ∀ t : Address, MeasurableSet {x | t ∈ (T x).carrier})
    (w t : Address) : MeasurableSet {x : X | forward S hS T x w = t} := by
  exact trace_fiber _ (fun p q i j => firstNat_fiber _
    (fun k => match_borel S hS T hT (p ++ [i]) (q ++ [k])) j) w t

theorem missing_borel [MeasurableSpace X] (S : RootedTree) (hS : S.Valid)
    (T : X → RootedTree) (hT : ∀ t : Address, MeasurableSet {x | t ∈ (T x).carrier})
    (p q : Address) (i : ℕ) : MeasurableSet {x : X | Missing S hS T p q x i} := by
  have he : {x : X | Missing S hS T p q x i} =
      {x : X | p ++ [i] ∈ S.carrier} ∩
        ⋂ j : ℕ, {x : X | Match S hS T (p ++ [i]) (q ++ [j]) x}ᶜ := by
    ext x
    simp [Missing]
  rw [he]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun _ =>
    (match_borel S hS T hT _ _).compl)

theorem reverse_fiber [MeasurableSpace X] (S : RootedTree) (hS : S.Valid)
    (T : X → RootedTree) (hT : ∀ t : Address, MeasurableSet {x | t ∈ (T x).carrier})
    (w t : Address) : MeasurableSet {x : X | reverse S hS T x w = t} := by
  exact trace_fiber _ (fun p q _ j => firstNat_fiber _
    (fun k => missing_borel S hS T hT q p k) j) w t

theorem forward_match (S : RootedTree) (hS : S.Valid) (T : X → RootedTree)
    {x : X} (h : Match S hS T [] [] x) (w : Address) (hw : w ∈ S.carrier) :
    Match S hS T w (forward S hS T x w) x := by
  induction w using List.reverseRecOn with
  | nil => simpa only [forward,trace_root] using h
  | append_singleton p i ih =>
    have hp := S.parent p i hw
    have hnext := ((match_iff S hS T hp).mp (ih hp)).2 i hw
    unfold forward
    rw [trace_child]
    exact firstNat_spec hnext

theorem exists_missing (S : RootedTree) (hS : S.Valid) (T : X → RootedTree)
    {p q : Address} {x : X} (hp : p ∈ S.carrier)
    (hq : q ∈ (T x).carrier) (hn : ¬ Match S hS T p q x) :
    ∃ i, Missing S hS T p q x i := by
  by_contra he
  apply hn
  refine (match_iff S hS T hp).mpr ⟨hq,?_⟩
  intro i hi
  by_contra hj
  exact he ⟨i,hi,not_exists.mp hj⟩

theorem reverse_nonmatch (S : RootedTree) (hS : S.Valid) (T : X → RootedTree)
    {x : X} (h : ¬ Match S hS T [] [] x) (w : Address) (hw : w ∈ (T x).carrier) :
    reverse S hS T x w ∈ S.carrier ∧ ¬ Match S hS T (reverse S hS T x w) w x := by
  induction w using List.reverseRecOn with
  | nil => simpa only [reverse,trace_root] using (show [] ∈ S.carrier ∧ ¬ Match S hS T [] [] x from ⟨S.root,h⟩)
  | append_singleton p i ih =>
    have hp := (T x).parent p i hw
    obtain ⟨hq,hn⟩ := ih hp
    have hnext := firstNat_spec (exists_missing S hS T hq hp hn)
    unfold reverse
    rw [trace_child]
    exact ⟨hnext.1,hnext.2 i⟩

theorem reverse_step (S : RootedTree) (hS : S.Valid) (T : X → RootedTree)
    {x : X} (h : ¬ Match S hS T [] [] x) {w v : Address} (hv : TreeStep (T x).carrier v w) :
    TreeStep S.carrier (reverse S hS T x v) (reverse S hS T x w) := by
  obtain ⟨i, rfl, hi⟩ := hv
  refine ⟨firstNat (fun j => Missing S hS T (reverse S hS T x w) w x j), ?_,
    (reverse_nonmatch S hS T h _ hi).1⟩
  exact trace_child _ _ _ _

theorem forward_step (S : RootedTree) (hS : S.Valid) (T : X → RootedTree)
    {x : X} (h : Match S hS T [] [] x) {w v : Address} (hv : TreeStep S.carrier v w) :
    TreeStep (T x).carrier (forward S hS T x v) (forward S hS T x w) := by
  obtain ⟨i, rfl, hi⟩ := hv
  refine ⟨firstNat (fun j => Match S hS T (w ++ [i]) (forward S hS T x w ++ [j]) x), ?_,
    ((match_iff S hS T hi).mp (forward_match S hS T h _ hi)).1⟩
  exact trace_child _ _ _ _

theorem reflects_acc {S T : Set Address} (f : Address → Address)
    (hf : ∀ {v w : Address}, TreeStep T v w → TreeStep S (f v) (f w))
    {w : Address} (hw : Acc (TreeStep S) (f w)) : Acc (TreeStep T) w := by
  have lower (u : Address) (hu : Acc (TreeStep S) u) :
      ∀ v : Address, f v = u → Acc (TreeStep T) v := by
    induction hu with
    | intro u hu ih =>
      intro v hv
      refine Acc.intro v fun v' h' => ih (f v') ?_ v' rfl
      simpa only [hv] using hf h'
  exact lower (f w) hw w rfl

theorem guarded_dichotomy [MeasurableSpace X] (S : RootedTree) (hS : S.Valid)
    (T : X → RootedTree) (hT : ∀ t : Address, MeasurableSet {x | t ∈ (T x).carrier}) :
    ∃ (E : Set X) (f r : X → Address → Address), MeasurableSet E ∧
      (∀ p q, MeasurableSet {x | f x p = q}) ∧ (∀ p q, MeasurableSet {x | r x p = q}) ∧
      (∀ x, f x [] = [] ∧ r x [] = []) ∧
      (∀ x ∈ E, ∀ v w, TreeStep S.carrier v w → TreeStep (T x).carrier (f x v) (f x w)) ∧
      (∀ x ∉ E, ∀ v w, TreeStep (T x).carrier v w → TreeStep S.carrier (r x v) (r x w)) ∧
      (∀ x ∉ E, (T x).Valid) := by
  refine ⟨{x | Match S hS T [] [] x}, forward S hS T, reverse S hS T,
    match_borel S hS T hT [] [], forward_fiber S hS T hT, reverse_fiber S hS T hT,
    fun _ => ⟨trace_root _ _,trace_root _ _⟩, fun _ hx _ _ => forward_step S hS T hx,
    fun _ hx _ _ => reverse_step S hS T hx, ?_⟩
  intro x hx
  refine reflects_acc (reverse S hS T x) (reverse_step S hS T hx) ?_
  simpa only [reverse,trace_root] using (show Acc (TreeStep S.carrier) [] from hS)

#print axioms guarded_dichotomy
end X
/-- Three actual local Boolean operations after evaluating a clopen leaf at the
fixed diagonal argument. Unused child payloads never enter the evaluation. -/
inductive LocalOp where
  | literal : Bool → LocalOp
  | negate : LocalOp
  | join : LocalOp
  deriving DecidableEq

section GuardedEvaluation
variable {X : Type*}

def TruthAt (S : RootedTree) (r : X → Address → Address) (op : X → Address → LocalOp)
    {a : Address} (h : Acc (TreeStep S.carrier) a) : X → Address → Prop :=
  h.recOn (motive := fun _ _ => X → Address → Prop) fun p _ rec x t =>
    r x t = p ∧ match op x t with
    | .literal b => b = true
    | .negate => ¬ ∃ i : ℕ, ∃ hi : p ++ [i] ∈ S.carrier,
        rec (p ++ [i]) (step_child p i hi) x (t ++ [0])
    | .join => ∃ j i : ℕ, ∃ hi : p ++ [i] ∈ S.carrier,
        rec (p ++ [i]) (step_child p i hi) x (t ++ [j])

theorem truthAt_eq (S : RootedTree) (r : X → Address → Address) (op : X → Address → LocalOp)
    {a : Address} (h : Acc (TreeStep S.carrier) a) (x : X) (t : Address) :
    TruthAt S r op h x t ↔ r x t = a ∧ match op x t with
    | .literal b => b = true
    | .negate => ¬ ∃ i : ℕ, ∃ hi : a ++ [i] ∈ S.carrier,
        TruthAt S r op (h.inv (step_child a i hi)) x (t ++ [0])
    | .join => ∃ j i : ℕ, ∃ hi : a ++ [i] ∈ S.carrier,
        TruthAt S r op (h.inv (step_child a i hi)) x (t ++ [j]) := by
  cases h
  rfl

theorem truthAt_fiber (S : RootedTree) (r : X → Address → Address)
    (op : X → Address → LocalOp) {a : Address} (h : Acc (TreeStep S.carrier) a)
    {x : X} {t : Address} (ht : TruthAt S r op h x t) : r x t = a :=
  ((truthAt_eq S r op h x t).mp ht).1

theorem truthAt_borel [MeasurableSpace X] (S : RootedTree)
    (r : X → Address → Address) (hr : ∀ w t, MeasurableSet {x | r x w = t})
    (op : X → Address → LocalOp) (hop : ∀ w k, MeasurableSet {x | op x w = k})
    {a : Address} (h : Acc (TreeStep S.carrier) a) (t : Address) :
    MeasurableSet {x : X | TruthAt S r op h x t} := by
  induction h generalizing t with
  | intro a h ih =>
    let D (j : ℕ) : Set X :=
      ⋃ (i : ℕ) (hi : a ++ [i] ∈ S.carrier),
        {x | TruthAt S r op (h _ (step_child a i hi)) x (t ++ [j])}
    have hD (j : ℕ) : MeasurableSet (D j) :=
      MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
        ih _ (step_child a i hi) (t ++ [j])
    have he : {x : X | TruthAt S r op (.intro a h) x t} =
        {x | r x t = a} ∩ ({x | op x t = .literal true} ∪
        ({x | op x t = .negate} ∩ (D 0)ᶜ) ∪
        ({x | op x t = .join} ∩ ⋃ j, D j)) := by
      ext x
      rw [mem_ofPred_eq,(truthAt_eq S r op (.intro a h) x t)]
      cases ho : op x t with
      | literal b => cases b <;> simp [D,ho]
      | negate => simp [D,ho]
      | join => simp [D,ho]
    rw [he]
    exact (hr t a).inter (((hop t _).union ((hop t _).inter (hD 0).compl)).union
      ((hop t _).inter (MeasurableSet.iUnion hD)))

def Truth (S : RootedTree) (hS : S.Valid) (r : X → Address → Address)
    (op : X → Address → LocalOp) (x : X) (t : Address) : Prop :=
  ∃ (a : Address) (ha : a ∈ S.carrier), TruthAt S r op (accessible_live S hS a ha) x t

theorem truth_borel [MeasurableSpace X] (S : RootedTree) (hS : S.Valid)
    (r : X → Address → Address) (hr : ∀ w t, MeasurableSet {x | r x w = t})
    (op : X → Address → LocalOp) (hop : ∀ w k, MeasurableSet {x | op x w = k})
    (t : Address) : MeasurableSet {x : X | Truth S hS r op x t} := by
  have he : {x : X | Truth S hS r op x t} =
      ⋃ (a : Address) (ha : a ∈ S.carrier),
        {x | TruthAt S r op (accessible_live S hS a ha) x t} := by
    ext x
    simp [Truth]
  rw [he]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun ha =>
    truthAt_borel S r hr op hop (accessible_live S hS a ha) t

theorem truth_of_fiber (S : RootedTree) (hS : S.Valid) (r : X → Address → Address)
    (op : X → Address → LocalOp) {x : X} {t a : Address} (ha : a ∈ S.carrier)
    (hr : r x t = a) :
    Truth S hS r op x t ↔ TruthAt S r op (accessible_live S hS a ha) x t := by
  constructor
  · rintro ⟨a',ha',ht⟩
    have he := truthAt_fiber S r op (accessible_live S hS a' ha') ht
    have haa : a' = a := he.symm.trans hr
    cases haa
    exact ht
  · exact fun ht => ⟨a,ha,ht⟩

theorem truth_of_children (S : RootedTree) (hS : S.Valid) (T : RootedTree)
    (r : X → Address → Address) (op : X → Address → LocalOp)
    {x : X} {t : Address} (ha : r x t ∈ S.carrier)
    (hmap : ∀ {v w : Address}, TreeStep T.carrier v w → TreeStep S.carrier (r x v) (r x w))
    (hNeg : op x t = .negate → t ++ [0] ∈ T.carrier)
    (hJoin : op x t = .join → ∀ j : ℕ, t ++ [j] ∈ T.carrier) :
    Truth S hS r op x t ↔ match op x t with
    | .literal b => b = true
    | .negate => ¬ Truth S hS r op x (t ++ [0])
    | .join => ∃ j : ℕ, Truth S hS r op x (t ++ [j]) := by
  have helper (j : ℕ) (hj : t ++ [j] ∈ T.carrier) :
      (∃ i : ℕ, ∃ hi : r x t ++ [i] ∈ S.carrier,
        TruthAt S r op ((accessible_live S hS (r x t) ha).inv (step_child (r x t) i hi))
          x (t ++ [j])) ↔ Truth S hS r op x (t ++ [j]) := by
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨_,hi,h⟩
    · intro h
      obtain ⟨i,he,hi⟩ := hmap (step_child t j hj)
      have hi' : r x t ++ [i] ∈ S.carrier := by rwa [← he]
      exact ⟨i,hi',(truth_of_fiber S hS r op hi' he).mp h⟩
  rw [truth_of_fiber S hS r op ha rfl, truthAt_eq]
  cases ho : op x t with
  | literal b => simp
  | negate => simp only [true_and, helper 0 (hNeg ho)]
  | join =>
    simp only [eq_self,true_and]
    exact exists_congr fun j => helper j (hJoin ho j)

theorem guard_truth_on_nonmatch [MeasurableSpace X] (S : RootedTree) (hS : S.Valid)
    (T : X → RootedTree) (hT : ∀ w, MeasurableSet {x | w ∈ (T x).carrier})
    (op : X → Address → LocalOp) (hop : ∀ w k, MeasurableSet {x | op x w = k})
    (hNeg : ∀ x t, t ∈ (T x).carrier → op x t = .negate → t ++ [0] ∈ (T x).carrier)
    (hJoin : ∀ x t, t ∈ (T x).carrier → op x t = .join →
      ∀ j : ℕ, t ++ [j] ∈ (T x).carrier) :
    ∃ b : X → Address → Prop, (∀ t, MeasurableSet {x | b x t}) ∧
      ∀ x, ¬ Match S hS T [] [] x → ∀ t, t ∈ (T x).carrier →
        (b x t ↔ match op x t with
        | .literal k => k = true
        | .negate => ¬ b x (t ++ [0])
        | .join => ∃ j : ℕ, b x (t ++ [j])) := by
  refine ⟨Truth S hS (reverse S hS T) op,
    truth_borel S hS _ (reverse_fiber S hS T hT) op hop,?_⟩
  intro x hx t ht
  exact truth_of_children S hS (T x) _ _ (reverse_nonmatch S hS T hx t ht).1
    (reverse_step S hS T hx) (hNeg x t ht) (hJoin x t ht)

#print axioms guard_truth_on_nonmatch
end GuardedEvaluation
end InvariantsUniversality.OpenJoining1042.GuardedTrees

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
abbrev Syntax (A : Type u) := List ℕ → A ⊕ Bool

def cut {A : Type u} (code : Syntax A) (i : ℕ) : Syntax A := fun w => code (i :: w)
def leaf {A : Type u} (a : A) : Syntax A := fun _ => Sum.inl a

def negate {A : Type u} (code : Syntax A) : Syntax A
  | [] => Sum.inr false
  | _ :: w => code w

def join {A : Type u} (codes : ℕ → Syntax A) : Syntax A
  | [] => Sum.inr true
  | i :: w => codes i w

end InvariantsUniversality.CompactIncompatibility.TreeLower

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function
open scoped Classical


abbrev permitted {A : Type u} (c : Syntax A) (w : List ℕ) (i : ℕ) : Prop :=
  c w = Sum.inr true ∨ c w = Sum.inr false ∧ i = 0

abbrev treeStep {A : Type u} (c : Syntax A) (v w : List ℕ) : Prop :=
  ∃ i, v = w ++ [i] ∧ permitted c w i

def reachLevel {A : Type u} (c : Syntax A) : ℕ → List ℕ → Prop
  | 0,w => w = []
  | n+1,w => ∃ p, reachLevel c n p ∧ treeStep c w p

def reachable {A : Type u} (c : Syntax A) (w : List ℕ) : Prop :=
  ∃ n, reachLevel c n w

def rawValid {A : Type u} (c : Syntax A) : Prop :=
  Acc (treeStep c) []

theorem reachable_root {A : Type u} (c : Syntax A) : reachable c [] := ⟨0,rfl⟩

theorem reachable_step {A : Type u} {c : Syntax A} {v w : List ℕ}
    (hw : reachable c w) (h : treeStep c v w) : reachable c v := by
  obtain ⟨n,hn⟩ := hw
  exact ⟨n+1,w,hn,h⟩

theorem acc_of_reachable {A : Type u} {c : Syntax A} (hV : rawValid c)
    {w : List ℕ} (hw : reachable c w) : Acc (treeStep c) w := by
  obtain ⟨n,hn⟩ := hw
  induction n generalizing w with
  | zero =>
    change w = [] at hn
    subst w
    exact hV
  | succ n ih =>
    obtain ⟨p,hp,hstep⟩ := hn
    exact (ih hp).inv hstep

/-- Ordinary unbounded decoding uses accessibility only at an actually
reached node; irrelevant data below terminal or non-live children is ignored. -/
noncomputable def decodeAt {A : Type u} {Y : Type v} (base : A → Set Y) (c : Syntax A)
    (w : List ℕ) (h : Acc (treeStep c) w) : Set Y :=
  h.recOn (motive := fun _ _ => Set Y) fun p _ rec =>
    if hnot : c p = Sum.inr false then
      (rec (p ++ [0]) ⟨0,rfl,Or.inr ⟨hnot,rfl⟩⟩)ᶜ
    else if hall : c p = Sum.inr true then
      ⋃ i, rec (p ++ [i]) ⟨i,rfl,Or.inl hall⟩
    else ⋃ a, if c p = Sum.inl a then base a else ∅

theorem decodeAt_leaf {A : Type u} {Y : Type v} (base : A → Set Y) {c : Syntax A}
    {w : List ℕ} (h : Acc (treeStep c) w) {a : A} (hc : c w = Sum.inl a) :
    decodeAt base c w h = base a := by
  cases h
  simp only [decodeAt,hc,Sum.inl_ne_inr,dite_false,Sum.inl.injEq]
  ext y
  simp

theorem decodeAt_negate {A : Type u} {Y : Type v} (base : A → Set Y) {c : Syntax A}
    {w : List ℕ} (h : Acc (treeStep c) w) (hc : c w = Sum.inr false) :
    decodeAt base c w h =
      (decodeAt base c (w++[0]) (h.inv ⟨0,rfl,Or.inr ⟨hc,rfl⟩⟩))ᶜ := by
  cases h
  simp only [decodeAt,dite_eq_left hc]

theorem decodeAt_join {A : Type u} {Y : Type v} (base : A → Set Y) {c : Syntax A}
    {w : List ℕ} (h : Acc (treeStep c) w) (hc : c w = Sum.inr true) :
    decodeAt base c w h =
      ⋃ i, decodeAt base c (w++[i]) (h.inv ⟨i,rfl,Or.inl hc⟩) := by
  have hn : c w ≠ Sum.inr false := by simp [hc]
  cases h
  simp only [decodeAt,dite_eq_right hn,dite_eq_left hc]

def TruthRecord {A : Type u} {Y : Type v} (base : A → Set Y) (c : Syntax A)
    (y : Y) (b : List ℕ → Bool) : Prop :=
  ∀ w, reachable c w →
    (∀ a, c w = Sum.inl a → (b w = true ↔ y ∈ base a)) ∧
    (c w = Sum.inr false → (b w = true ↔ b (w++[0]) ≠ true)) ∧
    (c w = Sum.inr true → (b w = true ↔ ∃ i, b (w++[i]) = true))

theorem exists_truthRecord {A : Type u} {Y : Type v} (base : A → Set Y) (c : Syntax A)
    (h : rawValid c) (y : Y) : ∃ b, TruthRecord base c y b := by
  classical
  let b (w : List ℕ) : Bool := if hw : reachable c w then
    decide (y ∈ decodeAt base c w (acc_of_reachable h hw)) else false
  have hb {w : List ℕ} (hw : reachable c w) :
      b w = true ↔ y ∈ decodeAt base c w (acc_of_reachable h hw) := by
    simp [b,hw]
  refine ⟨b,fun w hw => ⟨?_,?_,?_⟩⟩
  · intro a he
    rw [hb hw,decodeAt_leaf _ _ he]
  · intro he
    have hstep : treeStep c (w++[0]) w := ⟨0,rfl,Or.inr ⟨he,rfl⟩⟩
    rw [hb hw,decodeAt_negate _ _ he]
    exact (not_congr (hb (reachable_step hw hstep))).symm
  · intro he
    rw [hb hw,decodeAt_join _ _ he,mem_iUnion]
    exact exists_congr fun i => (hb (reachable_step hw ⟨i,rfl,Or.inl he⟩)).symm

theorem truthRecord_correct {A : Type u} {Y : Type v} {base : A → Set Y} {c : Syntax A}
    {y : Y} {b : List ℕ → Bool} (hb : TruthRecord base c y b)
    {w : List ℕ} (hw : reachable c w) (h : Acc (treeStep c) w) :
    b w = true ↔ y ∈ decodeAt base c w h := by
  induction h with
  | intro w h ih =>
    rcases hc : c w with a | _ | _
    · rw [decodeAt_leaf _ _ hc]
      exact (hb w hw).1 _ hc
    · have hstep : treeStep c (w++[0]) w := ⟨0,rfl,Or.inr ⟨hc,rfl⟩⟩
      rw [decodeAt_negate _ _ hc,(hb w hw).2.1 hc]
      exact not_congr (ih _ hstep (reachable_step hw hstep))
    · rw [decodeAt_join _ _ hc,(hb w hw).2.2 hc,mem_iUnion]
      exact exists_congr fun i =>
        ih _ ⟨i,rfl,Or.inl hc⟩ (reachable_step hw ⟨i,rfl,Or.inl hc⟩)

theorem rawValid_iff_no_chain {A : Type u} (c : Syntax A) :
    rawValid c ↔ ¬ ∃ z : ℕ → List ℕ, z 0 = [] ∧
      ∀ n, treeStep c (z (n+1)) (z n) := by
  classical
  change Acc (treeStep c) [] ↔ _
  exact ⟨fun h hs => (not_acc_iff_exists_descending_chain.mpr hs) h,
    fun h => by_contra fun hn => h (not_acc_iff_exists_descending_chain.mp hn)⟩

#print axioms exists_truthRecord
#print axioms truthRecord_correct
#print axioms rawValid_iff_no_chain
end InvariantsUniversality.CompactIncompatibility.TreeLower
namespace InvariantsUniversality.CompactIncompatibility.TreeLower
open Set Function
open scoped Classical

theorem raw_cut_step {A : Type u} (c : Syntax A) (i : ℕ) (p q : List ℕ) :
    treeStep c (i::p) (i::q) ↔ treeStep (cut c i) p q := by
  simp [treeStep,permitted,cut]

theorem raw_acc_embed_cut {A : Type u} (c : Syntax A) (i : ℕ)
    {p : List ℕ} (h : Acc (treeStep (cut c i)) p) : Acc (treeStep c) (i::p) := by
  induction h with
  | intro p _ ih =>
    constructor
    intro t ht
    obtain ⟨j,rfl,hj⟩ := ht
    exact ih _ ⟨j,rfl,hj⟩

theorem raw_valid_leaf {A : Type u} (a : A) : rawValid (leaf a) := by
  constructor
  intro p hp
  simp [treeStep,permitted,leaf] at hp

theorem raw_valid_negate {A : Type u} {a : Syntax A} (ha : rawValid a) : rawValid (negate a) := by
  constructor
  intro p hp
  obtain ⟨j,rfl,hj⟩ := hp
  have hj0 : j=0 := by simpa [permitted,negate] using hj
  subst j
  exact raw_acc_embed_cut (negate a) 0 ha

theorem raw_valid_join {A : Type u} {a : ℕ → Syntax A} (ha : ∀ i, rawValid (a i)) :
    rawValid (join a) := by
  constructor
  intro p hp
  obtain ⟨j,rfl,_⟩ := hp
  exact raw_acc_embed_cut (join a) j (ha j)

theorem decode_cut {A : Type u} {Y : Type v} (base : A → Set Y)
    (c : Syntax A) (i : ℕ) {p : List ℕ} (h : Acc (treeStep (cut c i)) p) :
    decodeAt base c (i::p) (raw_acc_embed_cut c i h) = decodeAt base (cut c i) p h := by
  induction h with
  | intro p h ih =>
    rcases hp : c (i::p) with a | _ | _
    · rw [decodeAt_leaf _ _ hp,decodeAt_leaf _ _ (show cut c i p = .inl a from hp)]
    · rw [decodeAt_negate _ _ hp,decodeAt_negate _ _ (show cut c i p = .inr false from hp)]
      exact congrArg (fun a : Set Y => aᶜ) (ih _ ⟨0,rfl,Or.inr ⟨hp,rfl⟩⟩)
    · rw [decodeAt_join _ _ hp,decodeAt_join _ _ (show cut c i p = .inr true from hp)]
      exact iUnion_congr fun j => ih _ ⟨j,rfl,Or.inl hp⟩

noncomputable def decodeRoot {A : Type u} {Y : Type v} (base : A → Set Y)
    (c : Syntax A) (h : rawValid c) : Set Y := decodeAt base c [] h

@[simp] theorem decodeRoot_leaf {A : Type u} {Y : Type v} (base : A → Set Y) (a : A) :
    decodeRoot base (leaf a) (raw_valid_leaf a) = base a :=
  decodeAt_leaf _ _ rfl

@[simp] theorem decodeRoot_negate {A : Type u} {Y : Type v} (base : A → Set Y)
    (a : Syntax A) (ha : rawValid a) :
    decodeRoot base (negate a) (raw_valid_negate ha) = (decodeRoot base a ha)ᶜ := by
  exact (decodeAt_negate base (show Acc (treeStep (negate a)) [] from raw_valid_negate ha) rfl).trans
    (congrArg (fun S : Set Y => Sᶜ) (decode_cut base (negate a) 0 ha))

@[simp] theorem decodeRoot_join {A : Type u} {Y : Type v} (base : A → Set Y)
    (a : ℕ → Syntax A) (ha : ∀ i, rawValid (a i)) :
    decodeRoot base (join a) (raw_valid_join ha) = ⋃ i, decodeRoot base (a i) (ha i) := by
  exact (decodeAt_join base (show Acc (treeStep (join a)) [] from raw_valid_join ha) rfl).trans
    (iUnion_congr fun i => decode_cut base (join a) i (ha i))

theorem decodeRoot_congr {A : Type u} {Y : Type v} (base : A → Set Y) {a b : Syntax A}
    (h : a=b) (ha : rawValid a) (hb : rawValid b) :
    decodeRoot base a ha = decodeRoot base b hb := by subst b; rfl

open Set MeasurableSpace
open scoped Classical
theorem decodeAt_measurable {A : Type u} {Y : Type v} [MeasurableSpace Y]
    (base : A → Set Y) (hb : ∀ a, MeasurableSet (base a))
    {c : Syntax A} {w : List ℕ} (hv : Acc (treeStep c) w) :
    MeasurableSet (decodeAt base c w hv) := by
  induction hv with
  | intro w h ih =>
    rcases hc : c w with a | _ | _
    · rw [decodeAt_leaf _ _ hc]
      exact hb a
    · rw [decodeAt_negate _ _ hc]
      exact (ih _ ⟨0,rfl,Or.inr ⟨hc,rfl⟩⟩).compl
    · rw [decodeAt_join _ _ hc]
      exact MeasurableSet.iUnion fun i => ih _ ⟨i,rfl,Or.inl hc⟩
theorem every_generated_set_has_rawCode {A : Type u} {Y : Type v} (basic : A → Set Y)
    (a₀ : A) (h0 : basic a₀ = ∅) (S : Set Y)
    (hS : MeasurableSet[generateFrom (range basic)] S) :
    ∃ c : Syntax A, ∃ h : rawValid c, decodeRoot basic c h = S := by
  classical
  induction S,hS using generateFrom_induction with
  | hC B hB m =>
    obtain ⟨a,rfl⟩ := hB
    exact ⟨leaf a,raw_valid_leaf a,decodeRoot_leaf _ _⟩
  | empty => exact ⟨leaf a₀,raw_valid_leaf a₀,(decodeRoot_leaf _ _).trans h0⟩
  | compl B hB ih =>
    obtain ⟨c,hc,he⟩ := ih
    exact ⟨negate c,raw_valid_negate hc,(decodeRoot_negate _ _ _).trans (congrArg (·ᶜ) he)⟩
  | iUnion B hB ih =>
    choose c hc he using ih
    exact ⟨join c,raw_valid_join hc,(decodeRoot_join _ _ _).trans (iUnion_congr he)⟩

end InvariantsUniversality.CompactIncompatibility.TreeLower

namespace InvariantsUniversality.OpenJoining1042.RawGuard
open Set Function MeasurableSpace TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.CompactIncompatibility.TreeLower

abbrev Baire := ℕ → ℕ
abbrev Bits := ℕ → Bool

def finitePrefix (x : Baire) (n : ℕ) : Address :=
  List.ofFn fun i : Fin n => x i

theorem prefix_succ (x : Baire) (n : ℕ) :
    finitePrefix x (n+1) = finitePrefix x n ++ [x n] := by
  simpa only [finitePrefix,List.concat_eq_append,Fin.val_castSucc,Fin.val_last] using
    (List.ofFn_succ' (fun i : Fin (n+1) => x i.val))

def Branch (T : RootedTree) (z : Baire) : Prop :=
  ∀ n, finitePrefix z n ∈ T.carrier

theorem valid_iff_noBranch (T : RootedTree) : T.Valid ↔ ¬ ∃ z, Branch T z := by
  constructor
  · intro h
    rintro ⟨z,hz⟩
    apply (not_acc_iff_exists_descending_chain.mpr ⟨finitePrefix z,rfl,?_⟩) h
    exact fun n => ⟨z n,prefix_succ z n,hz (n+1)⟩
  · intro hn
    by_contra hbad
    obtain ⟨w,h0,hw⟩ := not_acc_iff_exists_descending_chain.mp hbad
    choose j hj using hw
    have he (n : ℕ) : w n = finitePrefix j n := by
      induction n with
      | zero => exact h0
      | succ n ih => rw [(hj n).1,ih,prefix_succ]
    refine hn ⟨j,fun n => ?_⟩
    cases n with
    | zero => exact T.root
    | succ n => exact he (n+1) ▸ (hj n).2

def Active {A : Type*} (c : Syntax A) (w : Address) : Prop :=
  w.reverseRecOn True fun p i h => h ∧ permitted c p i

@[simp] theorem active_root {A : Type*} (c : Syntax A) : Active c [] := by
  simp only [Active,List.reverseRecOn_nil]

@[simp] theorem active_child {A : Type*} (c : Syntax A) (w : Address) (i : ℕ) :
    Active c (w ++ [i]) ↔ Active c w ∧ permitted c w i := by
  simp only [Active,List.reverseRecOn_concat]

def syntaxTree {A : Type*} (c : Syntax A) : RootedTree where
  carrier := {w | Active c w}
  root := active_root c
  parent w i h := ((active_child c w i).mp h).1

theorem active_of_reachable {A : Type*} {c : Syntax A} {w : Address} (h : reachable c w) :
    Active c w := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing w with
  | zero =>
    change w = [] at hn
    subst w
    exact active_root c
  | succ n ih =>
    obtain ⟨p,hp,i,rfl,hi⟩ := hn
    exact (active_child c p i).mpr ⟨ih hp,hi⟩

theorem reachable_of_active {A : Type*} {c : Syntax A} {w : Address} (h : Active c w) :
    reachable c w := by
  induction w using List.reverseRecOn with
  | nil => exact reachable_root c
  | append_singleton p i ih =>
    obtain ⟨hp,hi⟩ := (active_child c p i).mp h
    exact reachable_step (ih hp) ⟨i,rfl,hi⟩

theorem syntaxTree_valid {A : Type*} (c : Syntax A) :
    (syntaxTree c).Valid ↔ rawValid c := by
  constructor
  · intro h
    have aux {p : Address} (hp : Acc (TreeStep (syntaxTree c).carrier) p) :
        Active c p → Acc (treeStep c) p := by
      induction hp with
      | intro p h' ih =>
        intro hp
        refine Acc.intro p ?_
        rintro w ⟨i,rfl,hi⟩
        have h : Active c (p ++ [i]) := (active_child c p i).mpr ⟨hp,hi⟩
        exact ih _ (step_child p i h) h
    exact aux h (active_root c)
  · intro h
    have aux {p : Address} (hp : Acc (treeStep c) p) :
        Acc (TreeStep (syntaxTree c).carrier) p := by
      induction hp with
      | intro p h' ih =>
        refine Acc.intro p ?_
        rintro w ⟨i,rfl,hi⟩
        exact ih _ ⟨i,rfl,((active_child c p i).mp hi).2⟩
    exact aux h

theorem syntax_tree_clopen {X A : Type*} [TopologicalSpace X]
    (c : X → Syntax A)
    (hc : ∀ w i, IsClopen {x | permitted (c x) w i}) (w : Address) :
    IsClopen {x | w ∈ (syntaxTree (c x)).carrier} := by
  induction w using List.reverseRecOn with
  | nil =>
    have he : {x | [] ∈ (syntaxTree (c x)).carrier} = univ :=
      eq_univ_of_forall (fun x => active_root (c x))
    rw [he]
    exact isClopen_univ
  | append_singleton p i ih =>
    have he : {x | p ++ [i] ∈ (syntaxTree (c x)).carrier} =
        {x | p ∈ (syntaxTree (c x)).carrier} ∩ {x | permitted (c x) p i} := by
      ext x
      exact active_child (c x) p i
    rw [he]
    exact ih.inter (hc p i)

def atom (p : Option Address) : Set Baire :=
  match p with
  | none => ∅
  | some w => {x | finitePrefix x w.length = w}

theorem atom_eq_cylinder (w : Address) :
    atom (some w) = PiNat.cylinder (fun i => (w[i]?).getD 0) w.length := by
  ext x
  constructor
  · intro hx
    change finitePrefix x w.length = w at hx
    intro i hi
    change x i = w[i]?.getD 0
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    have hix : i < (finitePrefix x w.length).length := by simpa only [finitePrefix,List.length_ofFn] using hi
    have he := congrArg (fun l : Address => l[i]?) hx
    rw [List.getElem?_eq_getElem hix,List.getElem?_eq_getElem hi,Option.some.injEq] at he
    simpa only [finitePrefix,List.getElem_ofFn] using he
  · intro hx
    apply List.ext_getElem
    · simp [finitePrefix]
    · intro i hi₁ hi₂
      simpa only [finitePrefix,List.getElem_ofFn, List.getElem?_eq_getElem hi₂, Option.getD_some] using hx i hi₂

theorem cylinder_is_closed (x : Baire) (n : ℕ) : IsClosed (PiNat.cylinder x n) := by
  rw [show PiNat.cylinder x n = ⋂ (i : ℕ) (_ : i < n), {z : Baire | z i = x i} by
    ext z
    simp [PiNat.mem_cylinder_iff]]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_apply i)

theorem atom_clopen (p : Option Address) : IsClopen (atom p) := by
  cases p with
  | none => exact isClopen_empty
  | some w =>
    rw [atom_eq_cylinder]
    exact ⟨cylinder_is_closed _ _,PiNat.isOpen_cylinder (fun _ => ℕ) _ _⟩

theorem atom_generate_borel : borel Baire = MeasurableSpace.generateFrom (range atom) := by
  let D : Set (Set Baire) := {s | ∃ (x : Baire) (n : ℕ), s = PiNat.cylinder x n}
  have he : D = range (fun w : Address => atom (some w)) := by
    ext s
    constructor
    · rintro ⟨x,n,rfl⟩
      refine ⟨finitePrefix x n,?_⟩
      have hn : (finitePrefix x n).length = n := by simp [finitePrefix]
      change atom (some (finitePrefix x n)) = PiNat.cylinder x n
      rw [atom_eq_cylinder,hn]
      apply PiNat.mem_cylinder_iff_eq.mp
      intro i hi
      have h' : i < (finitePrefix x n).length := hn.symm ▸ hi
      change ((finitePrefix x n)[i]?).getD 0 = x i
      rw [List.getElem?_eq_getElem h',Option.getD_some]
      simp only [finitePrefix,List.getElem_ofFn]
    · rintro ⟨w,rfl⟩
      change atom (some w) ∈ D
      rw [atom_eq_cylinder]
      exact ⟨_,_,rfl⟩
  have hBasis : IsTopologicalBasis D := PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)
  rw [hBasis.borel_eq_generateFrom]
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_mono
    rw [he]
    rintro _ ⟨w,rfl⟩
    exact ⟨some w,rfl⟩
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨p,rfl⟩
    cases p with
    | none =>
      exact @MeasurableSet.empty Baire (MeasurableSpace.generateFrom D)
    | some w =>
      have hw : atom (some w) ∈ D := by rw [he]; exact mem_range_self w
      exact @measurableSet_generateFrom Baire D (atom (some w)) hw

def readTag (n : ℕ) : Option Address ⊕ Bool :=
  (Encodable.decode n).getD (.inl none)

theorem readTag_encode (a : Option Address ⊕ Bool) : readTag (Encodable.encode a) = a := by
  simp [readTag]

theorem constant_clopen {X : Type*} [TopologicalSpace X] (p : Prop) :
    IsClopen {_x : X | p} := by
  by_cases hp : p
  · simpa only [Set.ofPred_true,hp] using (isClopen_univ : IsClopen (Set.univ : Set X))
  · simpa only [Set.ofPred_false,hp] using (isClopen_empty : IsClopen (∅ : Set X))

def forest (x : Baire) : Syntax (Option Address) :=
  join (fun i w => readTag (x (Nat.pair i (Encodable.encode w))))

def sourceTree (x : Baire) : RootedTree := syntaxTree (forest x)

theorem forest_tag_clopen (w : Address) (a : Option Address ⊕ Bool) :
    IsClopen {x : Baire | forest x w = a} := by
  cases w with
  | nil =>
    change IsClopen {x : Baire | Sum.inr true = a}
    exact constant_clopen _
  | cons i w =>
    change IsClopen ((fun x : Baire => x (Nat.pair i (Encodable.encode w))) ⁻¹'
      {n : ℕ | readTag n = a})
    exact (isClopen_discrete _).preimage (continuous_apply _)

theorem source_live_clopen (w : Address) : IsClopen {x : Baire | w ∈ (sourceTree x).carrier} := by
  apply syntax_tree_clopen forest ?_ w
  intro p i
  have he : {x : Baire | permitted (forest x) p i} =
      {x | forest x p = .inr true} ∪ ({x | forest x p = .inr false} ∩ {x : Baire | i = 0}) := by
    ext x
    rfl
  rw [he]
  exact (forest_tag_clopen _ _).union ((forest_tag_clopen _ _).inter (constant_clopen _))

theorem forest_represents_every_Borel_bitmap (g : Baire → Bits) (hg : Measurable g) :
    ∃ c : Baire, ∃ h : rawValid (forest c), ∀ z : Baire, ∀ i : ℕ,
      z ∈ decodeAt atom (forest c) [i]
        (h.inv ⟨i,rfl,Or.inl rfl⟩) ↔ g z i = true := by
  have hset (i : ℕ) : MeasurableSet[MeasurableSpace.generateFrom (range atom)] {z : Baire | g z i = true} := by
    rw [← atom_generate_borel]
    rw [← BorelSpace.measurable_eq]
    exact ((measurable_pi_apply i).comp hg) (measurableSet_singleton true)
  choose d hd he using fun i => every_generated_set_has_rawCode atom none rfl _ (hset i)
  let c : Baire := fun n =>
    Encodable.encode (d (Nat.unpair n).1 ((Encodable.decode (Nat.unpair n).2).getD []))
  have hC : forest c = join d := by
    funext w
    cases w with
    | nil => rfl
    | cons i w =>
      change readTag (c (Nat.pair i (Encodable.encode w))) = d i w
      simp [c,readTag_encode]
  refine ⟨c,?_,?_⟩
  · rw [hC]
    exact raw_valid_join hd
  · intro z i
    have hc : cut (forest c) i = d i := by rw [hC]; rfl
    have hD : rawValid (cut (forest c) i) := by rw [hc]; exact hd i
    change z ∈ decodeAt atom (forest c) (i :: [])
      (raw_acc_embed_cut (forest c) i hD) ↔ g z i = true
    rw [decode_cut atom (forest c) i hD]
    have hRoot := decodeRoot_congr atom hc hD (hd i)
    change decodeAt atom (cut (forest c) i) [] hD =
      decodeAt atom (d i) [] (hd i) at hRoot
    rw [hRoot]
    exact Set.ext_iff.mp (he i) z

#print axioms syntaxTree_valid
#print axioms source_live_clopen
#print axioms forest_represents_every_Borel_bitmap

section Certificates

theorem select_clopen {X A : Type*} [TopologicalSpace X] (f : X → A)
    (hf : ∀ a, IsClopen {x | f x = a}) (U : A → Set X)
    (hU : ∀ a, IsClopen (U a)) : IsClopen {x | x ∈ U (f x)} := by
  have open_select (P : A → Set X) (hP : ∀ a, IsOpen (P a)) :
      IsOpen {x | x ∈ P (f x)} := by
    rw [show {x | x ∈ P (f x)} = ⋃ a, {x | f x = a} ∩ P a by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨f x,rfl,h⟩,fun ⟨a,h,hm⟩ => h.symm ▸ hm⟩]
    exact isOpen_iUnion fun a => (hf a).isOpen.inter (hP a)
  exact ⟨isOpen_compl_iff.mp (open_select (fun a => (U a)ᶜ) (fun a => (hU a).isClosed.isOpen_compl)),
    open_select U fun a => (hU a).isOpen⟩

theorem clopen_implication {X : Type*} [TopologicalSpace X] {P Q : X → Prop}
    (hP : IsClopen {x | P x}) (hQ : IsClopen {x | Q x}) :
    IsClopen {x | P x → Q x} := by
  have he : {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} := by
    ext x
    simp [imp_iff_not_or]
  rw [he]
  exact hP.compl.union hQ

theorem prefix_fiber_clopen (n : ℕ) (w : Address) :
    IsClopen {z : Baire | finitePrefix z n = w} := by
  by_cases h : w.length = n
  · rw [← h]
    exact atom_clopen (some w)
  · have he : {z : Baire | finitePrefix z n = w} = ∅ := by
      ext z
      simp only [mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro hz
      have := congrArg List.length hz
      exact h (by simpa only [finitePrefix,List.length_ofFn] using this.symm)
    rw [he]
    exact isClopen_empty

noncomputable def localOp (x : Baire) (t : Address) : LocalOp :=
  match forest x t with
  | .inl a => .literal (decide (x ∈ atom a))
  | .inr false => .negate
  | .inr true => .join

theorem localOp_clopen (t : Address) (k : LocalOp) : IsClopen {x : Baire | localOp x t = k} := by
  let U (a : Option Address ⊕ Bool) : Set Baire := {x |
    (match a with
    | .inl r => LocalOp.literal (decide (x ∈ atom r))
    | .inr false => .negate
    | .inr true => .join) = k}
  change IsClopen {x | x ∈ U (forest x t)}
  refine select_clopen (fun x => forest x t) (forest_tag_clopen t) U ?_
  intro a
  cases a with
  | inl a =>
    cases k with
    | literal b =>
      cases b with
      | false =>
        change IsClopen {x | LocalOp.literal (decide (x ∈ atom a)) = LocalOp.literal false}
        simp only [LocalOp.literal.injEq]
        rw [show {x | decide (x ∈ atom a) = false} = (atom a)ᶜ by
          ext x
          exact decide_eq_false_iff_not]
        exact (atom_clopen a).compl
      | true => simpa [U] using atom_clopen a
    | negate => simpa [U] using (constant_clopen (X := Baire) False)
    | join => simpa [U] using (constant_clopen (X := Baire) False)
  | inr b =>
    cases b with
    | false =>
      change IsClopen {_x : Baire | LocalOp.negate = k}
      exact constant_clopen _
    | true =>
      change IsClopen {_x : Baire | LocalOp.join = k}
      exact constant_clopen _

theorem localOp_legal_neg (x : Baire) (t : Address) (ht : t ∈ (sourceTree x).carrier)
    (ho : localOp x t = .negate) : t ++ [0] ∈ (sourceTree x).carrier := by
  refine (active_child (forest x) t 0).mpr ⟨ht,Or.inr ⟨?_,rfl⟩⟩
  rcases hc : forest x t with a | b
  · simp [localOp,hc] at ho
  · cases b <;> simp_all [localOp]

theorem localOp_legal_join (x : Baire) (t : Address) (ht : t ∈ (sourceTree x).carrier)
    (ho : localOp x t = .join) (i : ℕ) : t ++ [i] ∈ (sourceTree x).carrier := by
  refine (active_child (forest x) t i).mpr ⟨ht,Or.inl ?_⟩
  rcases hc : forest x t with a | b
  · simp [localOp,hc] at ho
  · cases b <;> simp_all [localOp]

abbrev BitsAt := Address → Bool
abbrev ChoiceAt := Address → ℕ

def Certifies (x : Baire) (b : BitsAt) (j : ChoiceAt) : Prop :=
  ∀ t : Address, t ∈ (sourceTree x).carrier →
    match localOp x t with
    | .literal v => b t = v
    | .negate => b t = !(b (t ++ [0]))
    | .join => (∀ i : ℕ, b (t ++ [i]) = true → b t = true) ∧
      (b t = true → b (t ++ [j t]) = true)

theorem certifies_truthRecord {x : Baire} {b : BitsAt} {j : ChoiceAt}
    (h : Certifies x b j) : TruthRecord atom (forest x) x b := by
  intro t ht
  have hc := h t (active_of_reachable ht)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    have he : b t = decide (x ∈ atom a) := by simpa only [localOp,ha] using hc
    rw [he,decide_eq_true_eq]
  · intro hneg
    have he : b t = !(b (t ++ [0])) := by simpa only [localOp,hneg] using hc
    rw [he]
    cases b (t ++ [0]) <;> decide
  · intro hjoin
    have he : (∀ i : ℕ, b (t ++ [i]) = true → b t = true) ∧
        (b t = true → b (t ++ [j t]) = true) := by simpa only [localOp,hjoin] using hc
    exact ⟨fun ht => ⟨j t,he.2 ht⟩,fun ⟨i,hi⟩ => he.1 i hi⟩

theorem truthRecord_certifies {x : Baire} {b : BitsAt} {j : ChoiceAt}
    (h : TruthRecord atom (forest x) x b)
    (hj : ∀ t : Address, t ∈ (sourceTree x).carrier → forest x t = .inr true →
      b t = true → b (t ++ [j t]) = true) : Certifies x b j := by
  intro t ht
  obtain ⟨hl,hn,ho⟩ := h t (reachable_of_active ht)
  rcases hc : forest x t with a | n
  · simp only [localOp,hc]
    specialize hl a hc
    cases hh : b t with
    | false =>
      have hNot : x ∉ atom a := fun he => Bool.false_ne_true (hh ▸ hl.mpr he)
      simp [hNot]
    | true =>
      have hYes : x ∈ atom a := hl.mp hh
      simp [hYes]
  · cases n with
    | false =>
      have he := hn hc
      simp only [localOp,hc]
      cases h₁ : b t <;> cases h₂ : b (t ++ [0]) <;> simp_all
    | true =>
      simp only [localOp,hc]
      exact ⟨fun i hi => (ho hc).mpr ⟨i,hi⟩,hj t ht hc⟩

theorem has_certificate {x : Baire} (h : rawValid (forest x)) : ∃ b j, Certifies x b j := by
  obtain ⟨b,hb⟩ := exists_truthRecord atom (forest x) h x
  refine ⟨b,fun t => firstNat (fun i => b (t ++ [i]) = true),truthRecord_certifies hb ?_⟩
  intro t ht ho hv
  exact firstNat_spec (((hb t (reachable_of_active ht)).2.2 ho).mp hv)

theorem source_bit_live (x : Baire) (n : ℕ) : [n] ∈ (sourceTree x).carrier := by
  exact (active_child (forest x) [] n).mpr ⟨active_root (forest x),Or.inl rfl⟩

theorem certificate_equation {x : Baire} (h : rawValid (forest x)) {b : BitsAt}
    {j : ChoiceAt} (hc : Certifies x b j) (n : ℕ) :
    b [n] = true ↔ x ∈ decodeAt atom (forest x) [n] (h.inv ⟨n,rfl,Or.inl rfl⟩) :=
  truthRecord_correct (certifies_truthRecord hc) (reachable_of_active (source_bit_live x n)) _

end Certificates

section ClosedWitness
variable {X : Type*} [TopologicalSpace X]

theorem clopen_bool_eq (f g : X → Bool) (hf : Continuous f) (hg : Continuous g) :
    IsClopen {x | f x = g x} :=
  (isClopen_discrete {b : Bool × Bool | b.1 = b.2}).preimage (hf.prodMk hg)

theorem clopen_bool_true (f : X → Bool) (hf : Continuous f) :
    IsClopen {x | f x = true} := (isClopen_discrete {true}).preimage hf

theorem syntax_branch_closed (x z : X → Baire) (hx : Continuous x) (hz : Continuous z) :
    IsClosed {v | Branch (sourceTree (x v)) (z v)} := by
  rw [show {v | Branch (sourceTree (x v)) (z v)} =
      ⋂ n : ℕ, {v | finitePrefix (z v) n ∈ (sourceTree (x v)).carrier} by
    ext v
    simp [Branch]]
  exact isClosed_iInter fun n => (select_clopen
    (fun v => finitePrefix (z v) n) (fun t => (prefix_fiber_clopen n t).preimage hz)
    (fun t => {v | t ∈ (sourceTree (x v)).carrier})
    (fun t => (source_live_clopen t).preimage hx)).isClosed

theorem certificate_closed (x : X → Baire) (b : X → BitsAt) (j : X → ChoiceAt)
    (hx : Continuous x) (hb : Continuous b) (hj : Continuous j) :
    IsClosed {v | Certifies (x v) (b v) (j v)} := by
  have BC (t : Address) : Continuous (fun v => b v t) := (continuous_apply t).comp hb
  have JC (t : Address) : Continuous (fun v => j v t) := (continuous_apply t).comp hj
  have BT (t : Address) : IsClopen {v | b v t = true} := clopen_bool_true _ (BC t)
  rw [show {v | Certifies (x v) (b v) (j v)} =
      ⋂ t : Address, {v | t ∈ (sourceTree (x v)).carrier →
        match localOp (x v) t with
        | .literal k => b v t = k
        | .negate => b v t = !(b v (t ++ [0]))
        | .join => (∀ i : ℕ, b v (t ++ [i]) = true → b v t = true) ∧
          (b v t = true → b v (t ++ [j v t]) = true)} by
    ext v
    simp [Certifies]]
  apply isClosed_iInter
  intro t
  have live := (source_live_clopen t).preimage hx
  have hOp (k : LocalOp) : IsClopen {v | localOp (x v) t = k} :=
    (localOp_clopen t k).preimage hx
  have jump : IsClopen {v | b v (t ++ [j v t]) = true} :=
    select_clopen (fun v => j v t) (fun i => (isClopen_discrete {i}).preimage (JC t))
      (fun i => {v | b v (t ++ [i]) = true}) (fun i => BT (t ++ [i]))
  have leaf (k : Bool) : IsClopen {v | b v t = k} :=
    (isClopen_discrete {k}).preimage (BC t)
  have neg : IsClopen {v | b v t = !(b v (t ++ [0]))} :=
    clopen_bool_eq _ _ (BC t) (continuous_of_discreteTopology.comp (BC _))
  have equ : {v | t ∈ (sourceTree (x v)).carrier →
      match localOp (x v) t with
      | .literal k => b v t = k
      | .negate => b v t = !(b v (t ++ [0]))
      | .join => (∀ i : ℕ, b v (t ++ [i]) = true → b v t = true) ∧
        (b v t = true → b v (t ++ [j v t]) = true)} =
      (⋂ k : Bool, {v | t ∈ (sourceTree (x v)).carrier → localOp (x v) t = .literal k →
        b v t = k}) ∩
      {v | t ∈ (sourceTree (x v)).carrier → localOp (x v) t = .negate →
        b v t = !(b v (t ++ [0]))} ∩
      (⋂ i : ℕ, {v | t ∈ (sourceTree (x v)).carrier → localOp (x v) t = .join →
        b v (t ++ [i]) = true → b v t = true}) ∩
      {v | t ∈ (sourceTree (x v)).carrier → localOp (x v) t = .join →
        b v t = true → b v (t ++ [j v t]) = true} := by
    ext v
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter]
    constructor
    · intro h
      refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
      · intro k hv ho
        simpa only [ho] using h hv
      · intro hv ho
        simpa only [ho] using h hv
      · intro i hv ho hi
        have hh := h hv
        simp only [ho] at hh
        exact hh.1 i hi
      · intro hv ho hi
        have hh := h hv
        simp only [ho] at hh
        exact hh.2 hi
    · rintro ⟨⟨⟨hl,hn⟩,hj'⟩,hw⟩ hv
      cases ho : localOp (x v) t with
      | literal k => exact hl k hv ho
      | negate => exact hn hv ho
      | join => exact ⟨fun i => hj' i hv ho,hw hv ho⟩
  rw [equ]
  exact (((isClosed_iInter fun k => (clopen_implication live
    (clopen_implication (hOp (.literal k)) (leaf k))).isClosed).inter
    (clopen_implication live (clopen_implication (hOp .negate) neg)).isClosed).inter
    (isClosed_iInter fun i => (clopen_implication live (clopen_implication (hOp .join)
      (clopen_implication (BT (t ++ [i])) (BT t)))).isClosed)).inter
    (clopen_implication live (clopen_implication (hOp .join) (clopen_implication (BT t) jump))).isClosed

abbrev Witness := Bool × (ℕ × (BitsAt × (ChoiceAt × Baire)))

def Bad (x : Baire) (y : Bits) (z : Witness) : Prop :=
  (z.1 = false ∧ Branch (sourceTree x) z.2.2.2.2) ∨
  (z.1 = true ∧ Certifies x z.2.2.1 z.2.2.2.1 ∧ y z.2.1 ≠ z.2.2.1 [z.2.1])

theorem bad_closed (x : X → Baire) (y : X → Bits) (z : X → Witness)
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    IsClosed {v | Bad (x v) (y v) (z v)} := by
  have htag : Continuous (fun v => (z v).1) := continuous_fst.comp hz
  have hdigit : Continuous (fun v => (z v).2.1) := continuous_fst.comp (continuous_snd.comp hz)
  have hbits : Continuous (fun v => (z v).2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp hz))
  have hchoice : Continuous (fun v => (z v).2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hz)))
  have hbranch : Continuous (fun v => (z v).2.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp hz)))
  have hneq : IsClopen {v | y v (z v).2.1 ≠ (z v).2.2.1 [(z v).2.1]} :=
    select_clopen (fun v => (z v).2.1)
      (fun i => (isClopen_discrete {i}).preimage hdigit)
      (fun i => {v | y v i ≠ (z v).2.2.1 [i]})
      (fun i => (clopen_bool_eq _ _ ((continuous_apply i).comp hy)
        ((continuous_apply [i]).comp hbits)).compl)
  change IsClosed (({v | (z v).1 = false} ∩
    {v | Branch (sourceTree (x v)) (z v).2.2.2.2}) ∪
    ({v | (z v).1 = true} ∩ ({v | Certifies (x v) (z v).2.2.1 (z v).2.2.2.1} ∩
    {v | y v (z v).2.1 ≠ (z v).2.2.1 [(z v).2.1]})))
  exact ((isClosed_singleton.preimage htag).inter (syntax_branch_closed x _ hx hbranch)).union
    ((isClosed_singleton.preimage htag).inter ((certificate_closed x _ _ hx hbits hchoice).inter hneq.isClosed))

theorem bad_forbidden_at_diagonal (g : Baire → Bits) (hg : Measurable g) :
    ∃ c : Baire, (sourceTree c).Valid ∧ ∀ z : Witness, ¬ Bad c (g c) z := by
  obtain ⟨c,hc,he⟩ := forest_represents_every_Borel_bitmap g hg
  have hValid : (sourceTree c).Valid := (syntaxTree_valid _).mpr hc
  refine ⟨c,hValid,?_⟩
  intro z hz
  rcases hz with ⟨_,hbranch⟩ | ⟨_,hcert,hn⟩
  · exact (valid_iff_noBranch _).mp hValid ⟨_,hbranch⟩
  · have hEq := (certificate_equation hc hcert z.2.1).trans (he c z.2.1)
    apply hn
    have e : z.2.2.1 [z.2.1] = g c z.2.1 := by
      cases b : z.2.2.1 [z.2.1] <;> cases h' : g c z.2.1 <;> simp_all
    exact e.symm

theorem each_code_has_bad_witness (x : Baire) : ∃ y : Bits, ∃ z : Witness, Bad x y z := by
  by_cases h : rawValid (forest x)
  · obtain ⟨b,j,hj⟩ := has_certificate h
    refine ⟨fun n => if n = 0 then !(b [0]) else false, ⟨true,0,b,j,fun _ => 0⟩,
      Or.inr ⟨rfl,hj,?_⟩⟩
    change Bool.not (b [0]) ≠ b [0]
    cases b [0] <;> decide
  · have hb : ¬ (sourceTree x).Valid := fun he => h ((syntaxTree_valid _).mp he)
    obtain ⟨z,hz⟩ := not_not.mp ((not_congr (valid_iff_noBranch _)).mp hb)
    exact ⟨fun _ => false,⟨false,0,fun _ => false,fun _ => 0,z⟩,Or.inl ⟨rfl,hz⟩⟩

end ClosedWitness

end InvariantsUniversality.OpenJoining1042.RawGuard

namespace InvariantsUniversality.OpenJoining1042.ClosedTrees
open Set Function TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard

theorem prefix_equiv (p z : Baire) (n : ℕ) :
    finitePrefix z n = finitePrefix p n ↔ z ∈ PiNat.cylinder p n := by
  constructor
  · intro h i hi
    have h₁ : i < (finitePrefix z n).length := by simpa only [finitePrefix,List.length_ofFn] using hi
    have h₂ : i < (finitePrefix p n).length := by simpa only [finitePrefix,List.length_ofFn] using hi
    have hh := congrArg (fun l : Address => l[i]?) h
    rw [List.getElem?_eq_getElem h₁,List.getElem?_eq_getElem h₂,Option.some.injEq] at hh
    simpa only [finitePrefix,List.getElem_ofFn] using hh
  · intro h
    apply List.ext_getElem
    · simp [finitePrefix]
    · intro i hi _
      have hn : i < n := by simpa only [finitePrefix,List.length_ofFn] using hi
      simpa only [finitePrefix,List.getElem_ofFn] using h i hn

def sectionCarrier (H : Set (Baire × Baire)) (p : Baire) (w : Address) : Prop :=
  w = [] ∨ ∃ q z : Baire, (q,z) ∈ H ∧
    finitePrefix q w.length = finitePrefix p w.length ∧ finitePrefix z w.length = w

theorem prefix_take (z : Baire) (n m : ℕ) (hm : m ≤ n) :
    (finitePrefix z n).take m = finitePrefix z m := by
  apply List.ext_getElem
  · simp [finitePrefix,hm]
  · intro i h₁ _
    simp only [List.getElem_take,finitePrefix,List.getElem_ofFn]

def sectionTree (H : Set (Baire × Baire)) (p : Baire) : RootedTree where
  carrier := {w | sectionCarrier H p w}
  root := Or.inl rfl
  parent w i hw := by
    rcases hw with h | ⟨q,z,hH,hq,hz⟩
    · simp at h
    · right
      refine ⟨q,z,hH,?_,?_⟩
      · have hl : w.length ≤ (w ++ [i]).length := by simp
        have hh := congrArg (List.take w.length) hq
        rw [prefix_take q _ _ hl,prefix_take p _ _ hl] at hh
        exact hh
      · have hl : w.length ≤ (w ++ [i]).length := by simp
        have hh := congrArg (List.take w.length) hz
        rw [prefix_take z _ _ hl] at hh
        simpa using hh

theorem section_clopen (H : Set (Baire × Baire)) (w : Address) :
    IsClopen {p : Baire | w ∈ (sectionTree H p).carrier} := by
  by_cases hw : w = []
  · simp only [hw,sectionTree,mem_ofPred_eq,sectionCarrier,true_or]
    exact isClopen_univ
  · let G : Set Address := {r | ∃ q z : Baire, (q,z) ∈ H ∧
        finitePrefix q w.length = r ∧ finitePrefix z w.length = w}
    have he : {p : Baire | w ∈ (sectionTree H p).carrier} =
        {p : Baire | p ∈ (fun r : Address => {p : Baire | r ∈ G}) (finitePrefix p w.length)} := by
      ext p
      simp [sectionTree,sectionCarrier,G,hw]
    rw [he]
    exact select_clopen (fun p => finitePrefix p w.length) (prefix_fiber_clopen _) _
      (fun r => constant_clopen (r ∈ G))

theorem section_branch_iff {H : Set (Baire × Baire)} (hH : IsClosed H) (p z : Baire) :
    Branch (sectionTree H p) z ↔ (p,z) ∈ H := by
  constructor
  · intro h
    by_contra hz
    let D : Set (Set Baire) := {s | ∃ (x : Baire) (n : ℕ), s = PiNat.cylinder x n}
    have hb : IsTopologicalBasis D := PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)
    have hz' : (p,z) ∈ Hᶜ := hz
    obtain ⟨_, ⟨U,hU,V,hV,rfl⟩, ⟨hp,hz⟩, hsub⟩ :=
      (hb.prod hb).exists_subset_of_mem_open hz' hH.isOpen_compl
    obtain ⟨q,n,rfl⟩ := hU
    obtain ⟨w,m,rfl⟩ := hV
    let k := max n m + 1
    have hk : 0 < k := Nat.zero_lt_succ _
    have hcard : (finitePrefix z k).length = k := List.length_ofFn
    rcases h k with h0 | ⟨q',z',hh,hq',hz'⟩
    · have hz := congrArg List.length h0
      simp only [hcard,List.length_nil] at hz
      omega
    · rw [hcard] at hq' hz'
      have hp' := (prefix_equiv p q' k).mp hq'
      have hzz := (prefix_equiv z z' k).mp hz'
      have nk : n ≤ k := (le_max_left n m).trans (Nat.le_succ _)
      have mk : m ≤ k := (le_max_right n m).trans (Nat.le_succ _)
      have hzProduct : (q',z') ∈ PiNat.cylinder q n ×ˢ PiNat.cylinder w m :=
        ⟨fun i hi => (hp' i (lt_of_lt_of_le hi nk)).trans (hp i hi),
          fun i hi => (hzz i (lt_of_lt_of_le hi mk)).trans (hz i hi)⟩
      exact (hsub hzProduct) hh
  · intro h n
    right
    exact ⟨p,z,h,rfl,by simp [finitePrefix]⟩

def joinCarrier (S T : RootedTree) : Address → Prop
  | [] => True
  | 0 :: t => t ∈ S.carrier
  | 1 :: t => t ∈ T.carrier
  | (_ + 2) :: _ => False

def tagged (S T : RootedTree) : RootedTree where
  carrier := {w | joinCarrier S T w}
  root := trivial
  parent w i h := by
    cases w with
    | nil => trivial
    | cons k t =>
      cases k with
      | zero => exact S.parent t i h
      | succ k =>
        cases k with
        | zero => exact T.parent t i h
        | succ k => exact h

theorem tagged_embed (S T : RootedTree) {w v : Address} (h : TreeStep S.carrier v w) :
    TreeStep (tagged S T).carrier (0 :: v) (0 :: w) := by
  obtain ⟨i,rfl,hi⟩ := h
  exact ⟨i,rfl,hi⟩

theorem tagged_valid (S T : RootedTree) (hS : S.Valid) (hT : T.Valid) :
    (tagged S T).Valid := by
  have leftLift (w : Address) (h : Acc (TreeStep S.carrier) w) :
      Acc (TreeStep (tagged S T).carrier) (0 :: w) := by
    induction h with
    | intro w h ih =>
      refine Acc.intro _ ?_
      rintro v ⟨i,rfl,hi⟩
      exact ih _ (step_child w i hi)
  have rightLift (w : Address) (h : Acc (TreeStep T.carrier) w) :
      Acc (TreeStep (tagged S T).carrier) (1 :: w) := by
    induction h with
    | intro w h ih =>
      refine Acc.intro _ ?_
      rintro v ⟨i,rfl,hi⟩
      exact ih _ (step_child w i hi)
  refine Acc.intro [] ?_
  rintro v ⟨i,rfl,hi⟩
  cases i with
  | zero => exact leftLift [] hS
  | succ i =>
    cases i with
    | zero => exact rightLift [] hT
    | succ i => exact hi.elim

def prepend (i : ℕ) (z : Baire) : Baire
  | 0 => i
  | n+1 => z n

theorem prefix_prepend (i : ℕ) (z : Baire) (n : ℕ) :
    finitePrefix (prepend i z) (n+1) = i :: finitePrefix z n := by
  simpa only [finitePrefix,prepend,Fin.val_zero,Fin.val_succ] using (List.ofFn_succ (f := fun j : Fin (n+1) => prepend i z j.val))

theorem tagged_branch_right (S T : RootedTree) {z : Baire} (h : Branch T z) :
    Branch (tagged S T) (prepend 1 z) := by
  intro n
  cases n with
  | zero => exact (tagged S T).root
  | succ n =>
    rw [prefix_prepend]
    exact h n

theorem tagged_branch_left (S T : RootedTree) {z : Baire} (h : Branch S z) :
    Branch (tagged S T) (prepend 0 z) := by
  intro n
  cases n with
  | zero => exact (tagged S T).root
  | succ n =>
    rw [prefix_prepend]
    exact h n

theorem map_to_branch (S T : RootedTree) {z : Baire} (h : Branch T z) :
    (finitePrefix z 0 ∈ T.carrier) ∧ ∀ v w, TreeStep S.carrier v w →
      TreeStep T.carrier (finitePrefix z v.length) (finitePrefix z w.length) := by
  refine ⟨h 0,?_⟩
  rintro _ w ⟨i,rfl,_⟩
  refine ⟨z w.length,?_,h _⟩
  simpa only [List.length_append,List.length_singleton] using prefix_succ z w.length

#print axioms section_branch_iff
#print axioms tagged_valid
end InvariantsUniversality.OpenJoining1042.ClosedTrees
namespace InvariantsUniversality.OpenJoining1042.Packing
open Set Function
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.GuardedTrees

def tracks (A : ℕ → Baire) : Baire := fun i => A (Nat.unpair i).1 (Nat.unpair i).2
def lane (p : Baire) (i : ℕ) : Baire := fun j => p (Nat.pair i j)

@[simp] theorem lane_tracks (A : ℕ → Baire) (i : ℕ) : lane (tracks A) i = A i := by
  funext j
  simp [lane,tracks]

theorem lane_continuous (i : ℕ) : Continuous (fun p => lane p i) :=
  continuous_pi fun _ => continuous_apply _

theorem tracks_measurable {X : Type*} [MeasurableSpace X] (A : X → ℕ → Baire)
    (hA : ∀ i, Measurable (fun x => A x i)) : Measurable (fun x => tracks (A x)) :=
  measurable_pi_iff.mpr fun i => (measurable_pi_apply (Nat.unpair i).2).comp (hA _)

def flag (b : Bool) : ℕ := if b then 1 else 0
def unflag (n : ℕ) : Bool := decide (n = 1)

@[simp] theorem unflag_flag (b : Bool) : unflag (flag b) = b := by cases b <;> rfl

theorem flags_continuous : Continuous (fun (x : Bits) i => flag (x i)) :=
  continuous_pi fun i => (show Continuous flag from continuous_of_discreteTopology).comp (continuous_apply i)

theorem readFlags_continuous : Continuous (fun (x : Baire) i => unflag (x i)) :=
  continuous_pi fun i => (show Continuous unflag from continuous_of_discreteTopology).comp (continuous_apply i)

def addressAt (n : ℕ) : Address := (Encodable.decode n).getD []

@[simp] theorem addressAt_encode (p : Address) : addressAt (Encodable.encode p) = p := by
  simp [addressAt]

def pairTapes (p q : Baire) : Baire := tracks fun i => if i = 0 then p else q

@[simp] theorem lane_pair_zero (p q : Baire) : lane (pairTapes p q) 0 = p := by
  simp [pairTapes]

@[simp] theorem lane_pair_one (p q : Baire) : lane (pairTapes p q) 1 = q := by
  simp [pairTapes]

theorem pairTapes_continuous : Continuous (fun z : Baire × Baire => pairTapes z.1 z.2) :=
  continuous_pi fun i => by
    by_cases h : (Nat.unpair i).1 = 0
    · simpa only [pairTapes,tracks,ite_eq_left h,Function.comp_def] using
        (continuous_apply (Nat.unpair i).2).comp (continuous_fst : Continuous (Prod.fst : Baire × Baire → Baire))
    · simpa only [pairTapes,tracks,ite_eq_right h,Function.comp_def] using
        (continuous_apply (Nat.unpair i).2).comp (continuous_snd : Continuous (Prod.snd : Baire × Baire → Baire))

def witTrack (z : Witness) : ℕ → Baire
  | 0 => fun _ => flag z.1
  | 1 => fun _ => z.2.1
  | 2 => fun i => flag (z.2.2.1 (addressAt i))
  | 3 => fun i => z.2.2.2.1 (addressAt i)
  | _ + 4 => z.2.2.2.2

def encodeWitness (z : Witness) : Baire := tracks (witTrack z)

def decodeWitness (r : Baire) : Witness :=
  ⟨unflag (lane r 0 0),lane r 1 0,fun t => unflag (lane r 2 (Encodable.encode t)),
    fun t => lane r 3 (Encodable.encode t),lane r 4⟩

@[simp] theorem decode_encodeWitness (z : Witness) : decodeWitness (encodeWitness z) = z := by
  simp [decodeWitness,encodeWitness,witTrack]

theorem decodeWitness_continuous : Continuous decodeWitness := by
  unfold decodeWitness
  exact ((show Continuous unflag from continuous_of_discreteTopology).comp
    ((continuous_apply 0).comp (lane_continuous 0))).prodMk
    (((continuous_apply 0).comp (lane_continuous 1)).prodMk
      ((continuous_pi fun t : Address => (show Continuous unflag from continuous_of_discreteTopology).comp
        ((continuous_apply (Encodable.encode t)).comp (lane_continuous 2))).prodMk
          ((continuous_pi fun t : Address => (continuous_apply (Encodable.encode t)).comp (lane_continuous 3)).prodMk
            (lane_continuous 4))))

theorem encodeWitness_measurable {X : Type*} [MeasurableSpace X] (z : X → Witness)
    (hz : Measurable z) : Measurable (fun x => encodeWitness (z x)) := by
  apply tracks_measurable
  intro i
  cases i with
  | zero =>
    exact measurable_pi_iff.mpr fun _ =>
      (measurable_of_countable flag).comp (measurable_fst.comp hz)
  | succ i =>
    cases i with
    | zero => exact measurable_pi_iff.mpr fun _ => measurable_fst.comp (measurable_snd.comp hz)
    | succ i =>
      cases i with
      | zero =>
        exact measurable_pi_iff.mpr fun n => (measurable_of_countable flag).comp
          ((measurable_pi_apply (addressAt n)).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hz))))
      | succ i =>
        cases i with
        | zero =>
          exact measurable_pi_iff.mpr fun n => (measurable_pi_apply (addressAt n)).comp
            (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hz))))
        | succ i => exact measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hz)))

abbrev MapData := Bits × (Baire × (Address → Address))

def outputTrack (p : MapData) : ℕ → Baire
  | 0 => fun i => flag (p.1 i)
  | 1 => p.2.1
  | _ + 2 => fun i => Encodable.encode (p.2.2 (addressAt i))

def encodeMap (p : MapData) := tracks (outputTrack p)
def decodeY (z : Baire) : Bits := fun i => unflag (lane z 0 i)
def decodeV (z : Baire) : Baire := lane z 1
def decodeMap (z : Baire) (p : Address) : Address := addressAt (lane z 2 (Encodable.encode p))

@[simp] theorem decodeY_encode (p : MapData) : decodeY (encodeMap p) = p.1 := by
  funext i
  simp [encodeMap,decodeY,outputTrack]

@[simp] theorem decodeV_encode (p : MapData) : decodeV (encodeMap p) = p.2.1 := by
  simp [encodeMap,decodeV,outputTrack]

@[simp] theorem decodeMap_encode (p : MapData) : decodeMap (encodeMap p) = p.2.2 := by
  funext w
  simp [encodeMap,decodeMap,outputTrack]

theorem decodeY_continuous : Continuous decodeY := readFlags_continuous.comp (lane_continuous 0)

theorem decodeV_continuous : Continuous decodeV := lane_continuous 1

theorem decodeMap_fiber (p q : Address) : IsClopen {z : Baire | decodeMap z p = q} :=
  (isClopen_discrete {i : ℕ | addressAt i = q}).preimage
    ((continuous_apply (Encodable.encode p)).comp (lane_continuous 2))

theorem encodeMap_measurable {X : Type*} [MeasurableSpace X] (y : X → Bits) (v : X → Baire)
    (f : X → Address → Address) (hy : Measurable y) (hv : Measurable v)
    (hf : ∀ p q, MeasurableSet {x | f x p = q}) : Measurable (fun x => encodeMap (y x,v x,f x)) := by
  apply tracks_measurable
  intro i
  cases i with
  | zero =>
    exact measurable_pi_iff.mpr fun n => (measurable_of_countable flag).comp
      ((measurable_pi_apply n).comp hy)
  | succ i =>
    cases i with
    | zero => exact hv
    | succ i =>
      refine measurable_pi_iff.mpr fun n => measurable_to_countable' fun k => ?_
      have he : {x : X | Encodable.encode (f x (addressAt n)) = k} =
          ⋃ q : Address, ⋃ _ : Encodable.encode q = k, {x : X | f x (addressAt n) = q} := by
        ext x
        simp only [mem_ofPred_eq,mem_iUnion]
        exact ⟨fun h => ⟨f x (addressAt n),h,rfl⟩,fun ⟨q,h,h'⟩ => h'.symm ▸ h⟩
      change MeasurableSet {x | Encodable.encode (f x (addressAt n)) = k}
      rw [he]
      exact MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => hf _ _

#print axioms decode_encodeWitness
#print axioms encodeMap_measurable
end InvariantsUniversality.OpenJoining1042.Packing

namespace InvariantsUniversality.OpenJoining1042.FBU
open Set Function MeasureTheory TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.ClosedTrees
open InvariantsUniversality.OpenJoining1042.Packing

theorem guarded_bad_witness (S : RootedTree) (hS : S.Valid) :
    ∃ (y : Baire → Bits) (z : Baire → Witness), Measurable y ∧ Measurable z ∧
      ∀ x, ¬ Match S hS sourceTree [] [] x → Bad x (y x) (z x) := by
  obtain ⟨C,hC,hEval⟩ := guard_truth_on_nonmatch S hS sourceTree
    (fun w => (source_live_clopen w).isOpen.measurableSet) localOp
    (fun w k => (localOp_clopen w k).isOpen.measurableSet)
    localOp_legal_neg localOp_legal_join
  let b (x : Baire) (t : Address) : Bool := decide (C x t)
  let j (x : Baire) (t : Address) : ℕ := firstNat (fun i => C x (t ++ [i]))
  have hb : Measurable b := measurable_pi_iff.mpr fun t =>
    measurable_to_countable' fun v => by
      cases v with
      | false =>
        convert (hC t).compl using 1
        ext x
        simp [b]
      | true => simpa only [preimage,mem_singleton_iff,b,decide_eq_true_eq] using hC t
  have hj : Measurable j := measurable_pi_iff.mpr fun t =>
    measurable_to_countable' fun v => firstNat_fiber _ (fun i => hC (t ++ [i])) v
  let y (x : Baire) (i : ℕ) : Bool := if i = 0 then !(b x [0]) else false
  have hy : Measurable y := measurable_pi_iff.mpr fun i => by
    by_cases hi : i = 0
    · simpa only [y,ite_eq_left hi,Function.comp_def] using (measurable_of_countable Bool.not).comp
        ((measurable_pi_apply [0]).comp hb)
    · simp only [y,ite_eq_right hi]
      exact measurable_const
  let z (x : Baire) : Witness := ⟨true,0,b x,j x,fun _ => 0⟩
  have hz : Measurable z := measurable_const.prodMk
    (measurable_const.prodMk (hb.prodMk (hj.prodMk measurable_const)))
  refine ⟨y,z,hy,hz,fun x hx => Or.inr ⟨rfl,?_,?_⟩⟩
  · intro t ht
    have he := hEval x hx t ht
    have bTrue (w : Address) : b x w = true ↔ C x w := by simp [b]
    cases ho : localOp x t with
    | literal k =>
      simp only [ho] at he
      cases k with
      | false =>
        have hFalse : ¬ C x t := fun h => Bool.false_ne_true (he.mp h)
        simp [z,b,hFalse]
      | true =>
        have hTrue : C x t := he.mpr rfl
        simp [z,b,hTrue]
    | negate =>
      simp only [ho] at he
      change b x t = !(b x (t ++ [0]))
      have ht' : b x t = true ↔ b x (t ++ [0]) ≠ true :=
        (bTrue t).trans (he.trans (not_congr (bTrue (t ++ [0]))).symm)
      cases h₁ : b x t <;> cases h₂ : b x (t ++ [0]) <;> simp_all
    | join =>
      simp only [ho] at he
      refine ⟨?_,?_⟩
      · intro i hi
        exact (bTrue t).mpr (he.mpr ⟨i,(bTrue _).mp hi⟩)
      · intro hf
        exact (bTrue _).mpr (firstNat_spec (he.mp ((bTrue t).mp hf)))
  · change y x 0 ≠ b x [0]
    unfold y
    cases b x [0] <;> decide

def BadGraph : Set (Baire × Baire) :=
  {q | Bad (lane q.1 0) (fun i => unflag (lane q.1 1 i)) (decodeWitness q.2)}

theorem badGraph_closed : IsClosed BadGraph :=
  bad_closed _ _ _ ((lane_continuous 0).comp continuous_fst)
    (readFlags_continuous.comp ((lane_continuous 1).comp continuous_fst))
    (decodeWitness_continuous.comp continuous_snd)

def packBad (x : Baire) (y : Bits) : Baire := pairTapes x (fun i => flag (y i))

theorem packBad_continuous : Continuous (fun q : Baire × Bits => packBad q.1 q.2) :=
  pairTapes_continuous.comp (continuous_fst.prodMk (flags_continuous.comp continuous_snd))

theorem badGraph_encode (x : Baire) (y : Bits) (z : Witness) :
    (packBad x y,encodeWitness z) ∈ BadGraph ↔ Bad x y z := by
  simp [BadGraph,packBad]

def BadTree (x : Baire) (y : Bits) : RootedTree :=
  tagged (sourceTree x) (sectionTree BadGraph (packBad x y))

theorem badTree_member_clopen (w : Address) :
    IsClopen {r : Baire × Bits | w ∈ (BadTree r.1 r.2).carrier} := by
  cases w with
  | nil => exact isClopen_univ
  | cons i w =>
    cases i with
    | zero => exact (source_live_clopen w).preimage continuous_fst
    | succ i =>
      cases i with
      | zero => exact (section_clopen BadGraph w).preimage packBad_continuous
      | succ i => exact isClopen_empty

theorem badTree_branch {x : Baire} {y : Bits} {z : Witness} (h : Bad x y z) :
    Branch (BadTree x y) (prepend 1 (encodeWitness z)) :=
  tagged_branch_right _ _ ((section_branch_iff badGraph_closed _ _).mpr
    ((badGraph_encode x y z).mpr h))

theorem badTree_valid_of_no_bad {x : Baire} {y : Bits} (hS : (sourceTree x).Valid)
    (h : ∀ z : Witness, ¬ Bad x y z) : (BadTree x y).Valid := by
  apply tagged_valid _ _ hS
  refine (valid_iff_noBranch _).mpr ?_
  rintro ⟨z,hz⟩
  have he := (section_branch_iff badGraph_closed _ _).mp hz
  have hb : Bad x y (decodeWitness z) := by simpa [BadGraph,packBad] using he
  exact h _ hb

def InputTree (H : Set (Baire × Baire)) (u v : Baire) : RootedTree :=
  sectionTree H (pairTapes u v)

theorem inputTree_member_clopen (H : Set (Baire × Baire)) (w : Address) :
    IsClopen {r : Baire × Baire | w ∈ (InputTree H r.1 r.2).carrier} :=
  (section_clopen H w).preimage pairTapes_continuous

def TreeMap (S T : RootedTree) (f : Address → Address) : Prop :=
  f [] ∈ T.carrier ∧ ∀ v w, TreeStep S.carrier v w → TreeStep T.carrier (f v) (f w)

theorem treeMap_reflects {S T : RootedTree} {f : Address → Address} (h : TreeMap S T f)
    (ht : T.Valid) : S.Valid :=
  reflects_acc f (fun {v w} h' => h.2 v w h') (accessible_live T ht (f []) h.1)

theorem treeStep_clopen {X : Type*} [TopologicalSpace X] (S : X → RootedTree)
    (hS : ∀ w, IsClopen {x | w ∈ (S x).carrier}) (v w : Address) :
    IsClopen {x | TreeStep (S x).carrier v w} := by
  have he : {x | TreeStep (S x).carrier v w} =
      {x : X | ∃ i : ℕ, v = w ++ [i]} ∩ {x | v ∈ (S x).carrier} := by
    ext x
    simp [TreeStep, and_comm]
  rw [he]
  exact (constant_clopen _).inter (hS v)

def RelationSet (H : Set (Baire × Baire)) : Set (Baire × (Baire × Baire)) :=
  {r | TreeMap (InputTree H r.1 (decodeV r.2.2)) (BadTree r.2.1 (decodeY r.2.2))
    (decodeMap r.2.2)}

theorem treeMap_closed {X : Type*} [TopologicalSpace X] (S T : X → RootedTree)
    (f : X → Address → Address)
    (hS : ∀ w : Address, IsClopen {x | w ∈ (S x).carrier})
    (hT : ∀ w : Address, IsClopen {x | w ∈ (T x).carrier})
    (hf : ∀ v w : Address, IsClopen {x | f x v = w}) :
    IsClosed {x : X | TreeMap (S x) (T x) (f x)} := by
  have hRoot : IsClopen {x : X | f x [] ∈ (T x).carrier} :=
    select_clopen (fun x => f x []) (hf []) (fun q => {x | q ∈ (T x).carrier}) hT
  have hImageEdge (p q : Address) :
      IsClopen {x : X | TreeStep (T x).carrier (f x p) (f x q)} := by
    let U (v : Address) : Set X := {x | TreeStep (T x).carrier v (f x q)}
    have hU (v : Address) : IsClopen (U v) :=
      select_clopen (fun x => f x q) (hf q) (fun w => {x | TreeStep (T x).carrier v w})
        (fun w => treeStep_clopen T hT v w)
    exact select_clopen (fun x => f x p) (hf p) U hU
  have he : {x : X | TreeMap (S x) (T x) (f x)} =
      {x : X | f x [] ∈ (T x).carrier} ∩ ⋂ (v : Address) (w : Address),
        {x : X | TreeStep (S x).carrier v w → TreeStep (T x).carrier (f x v) (f x w)} := by
    ext x
    simp only [TreeMap,mem_ofPred_eq,mem_inter_iff,mem_iInter]
  rw [he]
  exact hRoot.isClosed.inter (isClosed_iInter fun v => isClosed_iInter fun w =>
    (clopen_implication (treeStep_clopen S hS v w) (hImageEdge v w)).isClosed)

abbrev UniformizerDomain := Baire × (Baire × Baire)

def inputParameter (r : UniformizerDomain) : Baire × Baire := (r.1,decodeV r.2.2)
def outputParameter (r : UniformizerDomain) : Baire × Bits := (r.2.1,decodeY r.2.2)

theorem inputParameter_continuous : Continuous inputParameter := by
  unfold inputParameter
  exact (continuous_fst : Continuous (Prod.fst : UniformizerDomain → Baire)).prodMk
    (decodeV_continuous.comp ((continuous_snd : Continuous (Prod.snd : Baire × Baire → Baire)).comp
      (continuous_snd : Continuous (Prod.snd : UniformizerDomain → Baire × Baire))))

theorem outputParameter_continuous : Continuous outputParameter := by
  unfold outputParameter
  have h : Continuous (Prod.snd : UniformizerDomain → Baire × Baire) := continuous_snd
  exact ((continuous_fst : Continuous (Prod.fst : Baire × Baire → Baire)).comp h).prodMk
    (decodeY_continuous.comp ((continuous_snd : Continuous (Prod.snd : Baire × Baire → Baire)).comp h))

theorem relation_input_fiber (H : Set (Baire × Baire)) (w : Address) :
    IsClopen {r : UniformizerDomain | w ∈ (InputTree H r.1 (decodeV r.2.2)).carrier} := by
  change IsClopen (inputParameter ⁻¹' {p : Baire × Baire | w ∈ (InputTree H p.1 p.2).carrier})
  exact (inputTree_member_clopen H w).preimage inputParameter_continuous

theorem relation_output_fiber (w : Address) :
    IsClopen {r : UniformizerDomain | w ∈ (BadTree r.2.1 (decodeY r.2.2)).carrier} := by
  change IsClopen (outputParameter ⁻¹' {p : Baire × Bits | w ∈ (BadTree p.1 p.2).carrier})
  exact (badTree_member_clopen w).preimage outputParameter_continuous

theorem relation_map_fiber (p q : Address) :
    IsClopen {r : UniformizerDomain | decodeMap r.2.2 p = q} := by
  have he : Continuous (fun r : UniformizerDomain => r.2.2) :=
    (continuous_snd : Continuous (Prod.snd : Baire × Baire → Baire)).comp
      (continuous_snd : Continuous (Prod.snd : UniformizerDomain → Baire × Baire))
  exact (decodeMap_fiber p q).preimage he

theorem relation_closed (H : Set (Baire × Baire)) : IsClosed (RelationSet H) := by
  unfold RelationSet
  exact @treeMap_closed UniformizerDomain _ (fun r => InputTree H r.1 (decodeV r.2.2))
    (fun r => BadTree r.2.1 (decodeY r.2.2)) (fun r => decodeMap r.2.2)
    (relation_input_fiber H) relation_output_fiber relation_map_fiber

theorem relation_feasible_everywhere (H : Set (Baire × Baire)) (u x : Baire) :
    ∃ z : Baire, (u,x,z) ∈ RelationSet H := by
  obtain ⟨y,z,hz⟩ := each_code_has_bad_witness x
  let v : Baire := fun _ => 0
  let b := prepend 1 (encodeWitness z)
  let f (t : Address) := finitePrefix b t.length
  refine ⟨encodeMap (y,v,f),?_⟩
  change TreeMap (InputTree H u (decodeV (encodeMap (y,v,f))))
    (BadTree x (decodeY (encodeMap (y,v,f)))) (decodeMap (encodeMap (y,v,f)))
  rw [decodeY_encode,decodeV_encode,decodeMap_encode]
  exact map_to_branch _ _ (badTree_branch hz)

def Selects (H : Set (Baire × Baire)) (u : Baire) : Prop :=
  ∃ f : Baire → Baire, Measurable f ∧ ∀ x, (u,x,f x) ∈ RelationSet H

theorem selector_reflects_valid (H : Set (Baire × Baire)) {u : Baire}
    (h : Selects H u) : ∃ v : Baire, (InputTree H u v).Valid := by
  obtain ⟨f,hf,h⟩ := h
  let g (x : Baire) := decodeY (f x)
  have hg : Measurable g := decodeY_continuous.measurable.comp hf
  obtain ⟨c,hS,hD⟩ := bad_forbidden_at_diagonal g hg
  exact ⟨decodeV (f c),treeMap_reflects (h c) (badTree_valid_of_no_bad hS hD)⟩

theorem selector_of_valid (H : Set (Baire × Baire)) {u v : Baire}
    (hS : (InputTree H u v).Valid) : Selects H u := by
  let S := InputTree H u v
  let E := {x | Match S hS sourceTree [] [] x}
  have hT (w : Address) : MeasurableSet {x | w ∈ (sourceTree x).carrier} :=
    (source_live_clopen w).isOpen.measurableSet
  have hE : MeasurableSet E := match_borel S hS sourceTree hT [] []
  obtain ⟨y,z,hy,hz,hBad⟩ := guarded_bad_witness S hS
  let high (x : Baire) (w : Address) := 0 :: forward S hS sourceTree x w
  let low (x : Baire) (w : Address) := finitePrefix (prepend 1 (encodeWitness (z x))) w.length
  let f (x : Baire) (w : Address) := if x ∈ E then high x w else low x w
  have hhigh (p q : Address) : MeasurableSet {x : Baire | high x p = q} := by
    cases q with
    | nil =>
      have he : {x : Baire | high x p = []} = ∅ := by ext x; simp [high]
      rw [he]
      exact MeasurableSet.empty
    | cons i q =>
      have he : {x : Baire | high x p = i :: q} =
          {x : Baire | (0 : ℕ) = i} ∩ {x | forward S hS sourceTree x p = q} := by
        ext x
        simp [high]
      rw [he]
      exact (MeasurableSet.const _).inter (forward_fiber S hS sourceTree hT p q)
  have hprepend : Measurable (prepend 1) := measurable_pi_iff.mpr fun i => by
    cases i with
    | zero => exact measurable_const
    | succ i => exact measurable_pi_apply i
  have hlow (p q : Address) : MeasurableSet {x : Baire | low x p = q} :=
    (hprepend.comp (encodeWitness_measurable z hz))
      ((prefix_fiber_clopen p.length q).isOpen.measurableSet)
  have hf (p q : Address) : MeasurableSet {x : Baire | f x p = q} := by
    have he : {x : Baire | f x p = q} =
        (E ∩ {x | high x p = q}) ∪ (Eᶜ ∩ {x | low x p = q}) := by
      ext x
      by_cases hx : x ∈ E <;> simp [f,hx]
    rw [he]
    exact (hE.inter (hhigh p q)).union (hE.compl.inter (hlow p q))
  refine ⟨fun x => encodeMap (y x,v,f x),encodeMap_measurable y _ f hy measurable_const hf,?_⟩
  intro x
  change TreeMap (InputTree H u (decodeV (encodeMap (y x,v,f x))))
    (BadTree x (decodeY (encodeMap (y x,v,f x)))) (decodeMap (encodeMap (y x,v,f x)))
  rw [decodeY_encode,decodeV_encode,decodeMap_encode]
  change TreeMap S (BadTree x (y x)) (f x)
  by_cases hx : x ∈ E
  · have hm : Match S hS sourceTree [] [] x := hx
    refine ⟨?_,fun w p h => ?_⟩
    · have hh : f x [] = [0] := by simp only [f,ite_eq_left hx,high,forward,trace_root]
      rw [hh]
      exact (sourceTree x).root
    · simpa only [f,ite_eq_left hx,high,BadTree] using tagged_embed _ _ (forward_step S hS sourceTree hm h)
  · have hb : Branch (BadTree x (y x)) (prepend 1 (encodeWitness (z x))) := badTree_branch (hBad x hx)
    simpa only [f,ite_eq_right hx,low,TreeMap,List.length_nil] using (map_to_branch S (BadTree x (y x)) hb)

theorem fully_feasible_closed_borel_uniformization (H : Set (Baire × Baire)) :
    IsClosed (RelationSet H) ∧ (∀ u x, ∃ z, (u,x,z) ∈ RelationSet H) ∧
      ∀ u, Selects H u ↔ ∃ v, (InputTree H u v).Valid :=
  ⟨relation_closed H,relation_feasible_everywhere H,
    fun _ => ⟨selector_reflects_valid H,fun ⟨_,hv⟩ => selector_of_valid H hv⟩⟩

#print axioms fully_feasible_closed_borel_uniformization
end InvariantsUniversality.OpenJoining1042.FBU
namespace InvariantsUniversality.OpenJoining1042.Projective
open Set Function MeasureTheory TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.ClosedTrees
open InvariantsUniversality.OpenJoining1042.Packing
open InvariantsUniversality.OpenJoining1042.FBU

def SigmaTwo {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ E : Set (X × Baire), AnalyticSet Eᶜ ∧ Prod.fst '' E = A

theorem analytic_pair_closed_source (A : Set (Baire × Baire)) (hA : AnalyticSet A) :
    ∃ H : Set (Baire × Baire), IsClosed H ∧ ∀ u v : Baire,
      (u,v) ∈ A ↔ ∃ z : Baire, (pairTapes u v,z) ∈ H := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨g,hg,hr⟩
  · exact ⟨∅,isClosed_empty,fun _ _ => by simp⟩
  · let H : Set (Baire × Baire) := {p | g p.2 = (lane p.1 0,lane p.1 1)}
    refine ⟨H,isClosed_eq (hg.comp continuous_snd)
      (((lane_continuous 0).comp continuous_fst).prodMk
        ((lane_continuous 1).comp continuous_fst)),?_⟩
    intro u v
    rw [← hr]
    simp [H]

theorem arbitrary_SigmaTwo_closed_total_uniformizer {A : Set Baire} (h : SigmaTwo A) :
    ∃ R : Set (Baire × (Baire × Baire)), IsClosed R ∧
      (∀ u x, ∃ z, (u,x,z) ∈ R) ∧
      ∀ u, u ∈ A ↔ ∃ f : Baire → Baire, Measurable f ∧ ∀ x, (u,x,f x) ∈ R := by
  obtain ⟨E,hE,hA⟩ := h
  obtain ⟨H,hH,hPair⟩ := analytic_pair_closed_source Eᶜ hE
  refine ⟨RelationSet H, relation_closed H, relation_feasible_everywhere H,?_⟩
  intro u
  change u ∈ A ↔ Selects H u
  rw [(fully_feasible_closed_borel_uniformization H).2.2]
  have he (v : Baire) : (InputTree H u v).Valid ↔ (u,v) ∈ E := by
    rw [valid_iff_noBranch]
    constructor
    · intro h
      by_contra ht
      obtain ⟨z,hz⟩ := (hPair u v).mp ht
      exact h ⟨z,(section_branch_iff hH _ _).mpr hz⟩
    · intro hv
      rintro ⟨z,hz⟩
      exact (hPair u v).mpr ⟨z,(section_branch_iff hH _ _).mp hz⟩ hv
  rw [← hA]
  constructor
  · rintro ⟨⟨_,v⟩,hv,rfl⟩
    exact ⟨v,(he v).mpr hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨(u,v),(he v).mp hv,rfl⟩

#print axioms arbitrary_SigmaTwo_closed_total_uniformizer
end InvariantsUniversality.OpenJoining1042.Projective
namespace InvariantsUniversality.OpenJoining1042.UpperCode
open Set Function MeasureTheory MeasurableSpace TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.Projective
open InvariantsUniversality.OpenJoining1042.Packing
open InvariantsUniversality.CompactIncompatibility.TreeLower

theorem borel_implies {X : Type*} [MeasurableSpace X] {P Q : X → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  rw [show {x | P x → Q x} = {x | P x}ᶜ ∪ {x | Q x} by ext x; simp [imp_iff_not_or]]
  exact hP.compl.union hQ

theorem borel_iff {X : Type*} [MeasurableSpace X] {P Q : X → Prop}
    (hP : MeasurableSet {x | P x}) (hQ : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x ↔ Q x} := by
  rw [show {x | P x ↔ Q x} = {x | P x → Q x} ∩ {x | Q x → P x} by
    ext x; simp [iff_iff_implies_and_implies]]
  exact (borel_implies hP hQ).inter (borel_implies hQ hP)

theorem truth_joint_borel {X : Type*} [MeasurableSpace X] (c z : X → Baire)
    (b : X → BitsAt) (hc : Measurable c) (hz : Measurable z) (hb : Measurable b) :
    MeasurableSet {x | TruthRecord atom (forest (c x)) (z x) (b x)} := by
  have live (p : Address) : MeasurableSet {x | reachable (forest (c x)) p} := by
    have he : {x | reachable (forest (c x)) p} = c ⁻¹' {u | p ∈ (sourceTree u).carrier} := by
      ext x
      exact ⟨active_of_reachable,reachable_of_active⟩
    rw [he]
    exact hc (source_live_clopen p).isOpen.measurableSet
  have Htag (p : Address) (a : Option Address ⊕ Bool) :
      MeasurableSet {x | forest (c x) p = a} :=
    hc (forest_tag_clopen p a).isOpen.measurableSet
  have Hbit (p : Address) : MeasurableSet {x | b x p = true} :=
    ((measurable_pi_apply p).comp hb) (measurableSet_singleton true)
  have Hatom (a : Option Address) : MeasurableSet {x | z x ∈ atom a} :=
    hz (atom_clopen a).isOpen.measurableSet
  have Hsome (p : Address) : MeasurableSet {x | ∃ i : ℕ, b x (p ++ [i]) = true} := by
    rw [show {x | ∃ i : ℕ, b x (p ++ [i]) = true} = ⋃ i : ℕ, {x | b x (p ++ [i]) = true} by
      ext x; simp]
    exact MeasurableSet.iUnion fun i => Hbit (p ++ [i])
  rw [show {x | TruthRecord atom (forest (c x)) (z x) (b x)} =
      ⋂ p : Address, {x | reachable (forest (c x)) p →
        (∀ a, forest (c x) p = .inl a → (b x p = true ↔ z x ∈ atom a)) ∧
        (forest (c x) p = .inr false → (b x p = true ↔ b x (p ++ [0]) ≠ true)) ∧
        (forest (c x) p = .inr true → (b x p = true ↔ ∃ i, b x (p ++ [i]) = true))} by
    ext x; simp [TruthRecord]]
  apply MeasurableSet.iInter
  intro p
  apply borel_implies (live p)
  have Hleaf : MeasurableSet {x | ∀ a, forest (c x) p = .inl a →
      (b x p = true ↔ z x ∈ atom a)} := by
    rw [show {x | ∀ a, forest (c x) p = .inl a → (b x p = true ↔ z x ∈ atom a)} =
        ⋂ a : Option Address, {x | forest (c x) p = .inl a → (b x p = true ↔ z x ∈ atom a)} by
      ext x; simp]
    exact MeasurableSet.iInter fun a => borel_implies (Htag p _) (borel_iff (Hbit p) (Hatom a))
  exact Hleaf.inter ((borel_implies (Htag p _) (borel_iff (Hbit p) (Hbit (p ++ [0])).compl)).inter
    (borel_implies (Htag p _) (borel_iff (Hbit p) (Hsome p))))

def outputBits (b : BitsAt) : Bits := fun i => b [i]

theorem outputBits_measurable : Measurable outputBits :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply [i]

noncomputable def readBitMap (c : Baire) (h : rawValid (forest c)) (x : Baire) : Bits :=
  fun n => decide (x ∈ decodeAt atom (forest c) [n] (h.inv ⟨n,rfl,Or.inl rfl⟩))

theorem readBitMap_measurable (c : Baire) (h : rawValid (forest c)) :
    Measurable (readBitMap c h) := by
  refine measurable_pi_iff.mpr fun n => measurable_to_countable' fun b => ?_
  have hB := decodeAt_measurable atom (fun a => (atom_clopen a).isOpen.measurableSet)
    (h.inv (show treeStep (forest c) [n] [] from ⟨n,rfl,Or.inl rfl⟩))
  cases b with
  | false =>
    convert hB.compl using 1
    ext x
    simp [readBitMap]
  | true =>
    convert hB using 1
    ext x
    simp [readBitMap]

theorem outputBits_exact (c : Baire) (h : rawValid (forest c)) {x : Baire}
    {b : BitsAt} (hb : TruthRecord atom (forest c) x b) :
    outputBits b = readBitMap c h x := by
  funext n
  have he := truthRecord_correct hb (reachable_of_active (source_bit_live c n))
    (h.inv (show treeStep (forest c) [n] [] from ⟨n,rfl,Or.inl rfl⟩))
  have he' : b [n] = true ↔ readBitMap c h x n = true :=
    he.trans (by simp [readBitMap])
  change b [n] = readBitMap c h x n
  cases h₁ : b [n] <;> cases h₂ : readBitMap c h x n <;> simp_all

def readTable (p : Baire) : BitsAt := fun t => unflag (p (Encodable.encode t))

theorem readTable_measurable : Measurable readTable :=
  measurable_pi_iff.mpr fun t => (measurable_of_countable unflag).comp (measurable_pi_apply (Encodable.encode t))

theorem readTable_surj : Surjective readTable := by
  intro b
  refine ⟨fun n => flag (b (addressAt n)),?_⟩
  funext t
  simp [readTable]

theorem raw_map_forall_upper
    (R : Set (Bits × (Baire × Bits))) (hR : MeasurableSet R) :
    SigmaTwo {p : Bits | ∃ g : Baire → Bits, Measurable g ∧ ∀ x, (p,x,g x) ∈ R} := by
  let Fail (k : Bits × Baire) : Prop :=
    ¬ rawValid (forest k.2) ∨ ∃ x : Baire, ∃ b : BitsAt,
      TruthRecord atom (forest k.2) x b ∧ (k.1,x,outputBits b) ∉ R
  let Accept : Set (Bits × Baire) := {k | ¬ Fail k}
  let W := (Bits × Baire) × (Baire × Baire)
  let Z : Set W := {w |
    Branch (sourceTree w.1.2) w.2.1 ∨
      (TruthRecord atom (forest w.1.2) w.2.1 (readTable w.2.2) ∧
        (w.1.1,w.2.1,outputBits (readTable w.2.2)) ∉ R)}
  have hBranch : MeasurableSet {w : W | Branch (sourceTree w.1.2) w.2.1} :=
    (syntax_branch_closed _ _ (continuous_snd.comp continuous_fst)
      (continuous_fst.comp continuous_snd)).measurableSet
  have hTruth : MeasurableSet {w : W | TruthRecord atom (forest w.1.2) w.2.1 (readTable w.2.2)} :=
    truth_joint_borel _ _ _ (measurable_snd.comp measurable_fst)
      (measurable_fst.comp measurable_snd) (readTable_measurable.comp (measurable_snd.comp measurable_snd))
  have hFail : MeasurableSet {w : W | (w.1.1,w.2.1,outputBits (readTable w.2.2)) ∉ R} :=
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_fst.comp measurable_snd).prodMk
      (outputBits_measurable.comp (readTable_measurable.comp (measurable_snd.comp measurable_snd))))) hR.compl
  have hZ : MeasurableSet Z := hBranch.union (hTruth.inter hFail)
  have he : Prod.fst '' Z = Acceptᶜ := by
    ext k
    change (∃ w, w ∈ Z ∧ w.1 = k) ↔ ¬ ¬ Fail k
    rw [not_not]
    constructor
    · rintro ⟨⟨k',z,b⟩,hz,rfl⟩
      rcases hz with hb | ⟨ht,hn⟩
      · left
        intro hv
        exact (valid_iff_noBranch _).mp ((syntaxTree_valid _).mpr hv) ⟨_,hb⟩
      · exact Or.inr ⟨z,readTable b,ht,hn⟩
    · rintro (hbad | ⟨z,b,ht,hn⟩)
      · have hn : ¬ (sourceTree k.2).Valid := fun h => hbad ((syntaxTree_valid _).mp h)
        obtain ⟨z,hz⟩ := not_not.mp ((not_congr (valid_iff_noBranch _)).mp hn)
        exact ⟨(k,z,fun _ => 0),Or.inl hz,rfl⟩
      · obtain ⟨r,rfl⟩ := readTable_surj b
        exact ⟨(k,z,r),Or.inr ⟨ht,hn⟩,rfl⟩
  let pack (t : Baire) : W := ((decodeY t,lane t 1),lane t 2,lane t 3)
  have hPackCont : Continuous pack :=
    (decodeY_continuous.prodMk (lane_continuous 1)).prodMk
      ((lane_continuous 2).prodMk (lane_continuous 3))
  have hPackMeas : Measurable pack :=
    (decodeY_continuous.measurable.prodMk (lane_continuous 1).measurable).prodMk
      ((lane_continuous 2).measurable.prodMk (lane_continuous 3).measurable)
  have hSurj : Surjective pack := by
    rintro ⟨⟨b,c⟩,x,z⟩
    let A : ℕ → Baire
      | 0 => fun i => flag (b i)
      | 1 => c
      | 2 => x
      | _ + 3 => z
    refine ⟨tracks A,?_⟩
    have hBits : decodeY (tracks A) = b := by
      funext i
      simp [decodeY,A]
    simp [pack,hBits,A]
  have hImage : Prod.fst '' Z = (Prod.fst ∘ pack) '' (pack ⁻¹' Z) := by
    ext k
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨t,rfl⟩ := hSurj w
      exact ⟨t,hw,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨pack t,ht,rfl⟩
  have hPolish : PolishSpace Baire := by constructor
  have hA : AnalyticSet (Prod.fst '' Z) := by
    rw [hImage]
    exact (hPackMeas hZ).analyticSet.image_of_continuous (continuous_fst.comp hPackCont)
  refine ⟨Accept,he ▸ hA,?_⟩
  ext p
  constructor
  · rintro ⟨⟨_,c⟩,hc,rfl⟩
    have hv : rawValid (forest c) := by
      by_contra h
      exact (show ¬ Fail (_,c) from hc) (Or.inl h)
    refine ⟨readBitMap c hv, readBitMap_measurable c hv,?_⟩
    intro x
    obtain ⟨b,hb⟩ := exists_truthRecord atom (forest c) hv x
    by_contra hn
    rw [← outputBits_exact c hv hb] at hn
    exact (show ¬ Fail (_,c) from hc) (Or.inr ⟨x,b,hb,hn⟩)
  · rintro ⟨g,hg,h⟩
    obtain ⟨c,hc,hcExact⟩ := forest_represents_every_Borel_bitmap g hg
    refine ⟨(p,c),?_,rfl⟩
    rintro (hi | ⟨x,b,hb,hn⟩)
    · exact hi hc
    · have eq : outputBits b = g x := by
        funext n
        have hEq := (truthRecord_correct hb (reachable_of_active (source_bit_live c n))
          (hc.inv (show treeStep (forest c) [n] [] from ⟨n,rfl,Or.inl rfl⟩))).trans (hcExact x n)
        change b [n] = g x n
        cases h₁ : b [n] <;> cases h₂ : g x n <;> simp_all
      exact hn (eq.symm ▸ h x)

#print axioms raw_map_forall_upper
end InvariantsUniversality.OpenJoining1042.UpperCode
namespace InvariantsUniversality.OpenJoining1042.Couplings
open Set Function MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (Cantor fairHaar)
noncomputable section

def xor (x y : Cantor) : Cantor := fun i => if x i then !y i else y i

theorem xor_continuous : Continuous (fun p : Cantor × Cantor => xor p.1 p.2) := by
  apply continuous_pi
  intro i
  let h (p : Bool × Bool) := if p.1 then !p.2 else p.2
  let ev (p : Cantor × Cantor) : Bool × Bool := (p.1 i,p.2 i)
  have he : Continuous ev :=
    ((continuous_apply i : Continuous (Function.eval i : Cantor → Bool)).comp continuous_fst).prodMk
      ((continuous_apply i : Continuous (Function.eval i : Cantor → Bool)).comp continuous_snd)
  change Continuous (h ∘ ev)
  exact (continuous_of_discreteTopology : Continuous h).comp he

theorem xor_fixed_continuous (s : Cantor) : Continuous (xor s) :=
  xor_continuous.comp (continuous_const.prodMk continuous_id)

theorem xor_comm (a b : Cantor) : xor a b = xor b a := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [xor,ha,hb]

theorem xor_cancel (a b : Cantor) : xor a (xor a b) = b := by
  funext i
  cases ha : a i <;> cases hb : b i <;> simp [xor,ha,hb]

theorem xor_double_shift (s a b : Cantor) : xor (xor s a) (xor s b) = xor a b := by
  funext i
  cases hs : s i <;> cases ha : a i <;> cases hb : b i <;> simp [xor,hs,ha,hb]

theorem xor_shift_slide (s a b : Cantor) : xor a (xor s b) = xor s (xor a b) := by
  funext i
  cases hs : s i <;> cases ha : a i <;> cases hb : b i <;> simp [xor,hs,ha,hb]

def shear (p : Cantor × Cantor) : Cantor × Cantor := (p.1,xor p.1 p.2)
def translate (s : Cantor) (p : Cantor × Cantor) : Cantor × Cantor :=
  (xor s p.1,xor s p.2)
def firstTranslate (s : Cantor) (p : Cantor × Cantor) : Cantor × Cantor :=
  (xor s p.1,p.2)

theorem shear_continuous : Continuous shear := continuous_fst.prodMk xor_continuous

theorem translate_continuous (s : Cantor) : Continuous (translate s) :=
  ((xor_fixed_continuous s).comp continuous_fst).prodMk
    ((xor_fixed_continuous s).comp continuous_snd)

theorem firstTranslate_continuous (s : Cantor) : Continuous (firstTranslate s) :=
  ((xor_fixed_continuous s).comp continuous_fst).prodMk continuous_snd

@[simp] theorem shear_shear (p : Cantor × Cantor) : shear (shear p) = p :=
  Prod.ext rfl (xor_cancel _ _)

theorem shear_translate (s : Cantor) (p : Cantor × Cantor) :
    shear (translate s p) = firstTranslate s (shear p) :=
  Prod.ext rfl (xor_double_shift _ _ _)

theorem translate_shear (s : Cantor) (p : Cantor × Cantor) :
    translate s (shear p) = shear (firstTranslate s p) := by
  have h := shear_translate s (shear p)
  simpa only [shear_shear] using congrArg shear h

def Symmetric (π : Measure (Cantor × Cantor)) : Prop :=
  ∀ s : Cantor, Measure.map (translate s) π = π

def CouplingLaw (π : Measure (Cantor × Cantor)) : Prop :=
  π.fst = fairHaar ∧ π.snd = fairHaar ∧ Symmetric π

def Glue (χ : Measure Cantor) : Measure (Cantor × Cantor) :=
  (fairHaar.prod χ).map shear

instance (χ : Measure Cantor) [IsProbabilityMeasure χ] : IsProbabilityMeasure (Glue χ) := by
  unfold Glue
  infer_instance

theorem glue_fst (χ : Measure Cantor) [IsProbabilityMeasure χ] :
    (Glue χ).fst = fairHaar := by
  unfold Glue Measure.fst
  rw [Measure.map_map measurable_fst shear_continuous.measurable]
  change Measure.map Prod.fst (fairHaar.prod χ) = fairHaar
  simp

theorem glue_snd (χ : Measure Cantor) [IsProbabilityMeasure χ] :
    (Glue χ).snd = fairHaar := by
  unfold Glue Measure.snd
  rw [Measure.map_map measurable_snd shear_continuous.measurable]
  change (fairHaar.prod χ).map (fun p => xor p.1 p.2) = fairHaar
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply xor_continuous.measurable hA,
    Measure.prod_apply_symm (hA.preimage xor_continuous.measurable)]
  have he (s : Cantor) :
      fairHaar ((fun a : Cantor => (a,s)) ⁻¹' ((fun p : Cantor × Cantor => xor p.1 p.2) ⁻¹' A)) =
        fairHaar A := by
    simp_rw [show (fun a : Cantor => (a,s)) ⁻¹' ((fun p => xor p.1 p.2) ⁻¹' A) = xor s ⁻¹' A by
      ext a; simp [xor_comm]]
    rw [← Measure.map_apply (xor_fixed_continuous s).measurable hA]
    exact congrArg (fun μ : Measure Cantor => μ A) (InvariantsUniversality.JPCube.fairHaar_translate s)
  simp_rw [he,lintegral_const,measure_univ,mul_one]

theorem glue_symmetric (χ : Measure Cantor) [IsProbabilityMeasure χ] :
    Symmetric (Glue χ) := by
  intro s
  unfold Glue
  rw [Measure.map_map (translate_continuous s).measurable shear_continuous.measurable]
  have he : translate s ∘ shear = shear ∘ firstTranslate s := funext (translate_shear s)
  rw [he, ← Measure.map_map shear_continuous.measurable (firstTranslate_continuous s).measurable]
  have hg : Measure.map (firstTranslate s) (fairHaar.prod χ) = fairHaar.prod χ := by
    change Measure.map (Prod.map (xor s) id) (fairHaar.prod χ) = _
    rw [← Measure.map_prod_map fairHaar χ (xor_fixed_continuous s).measurable measurable_id,
      Measure.map_id]
    exact congrArg (fun μ : Measure Cantor => μ.prod χ)
      (InvariantsUniversality.JPCube.fairHaar_translate s)
  rw [hg]

theorem glue_isCoupling (χ : Measure Cantor) [IsProbabilityMeasure χ] :
    CouplingLaw (Glue χ) := ⟨glue_fst χ,glue_snd χ,glue_symmetric χ⟩

theorem invariant_first_equals_product (ν : Measure (Cantor × Cantor))
    [IsProbabilityMeasure ν] (hν : ∀ s : Cantor, Measure.map (firstTranslate s) ν = ν) :
    ν = fairHaar.prod ν.snd := by
  apply Measure.ext_prod
  intro A D hA hD
  let K : Set ((Cantor × Cantor) × Cantor) :=
    {r | xor r.2 r.1.1 ∈ A ∧ r.1.2 ∈ D}
  have hm1 : Measurable (fun r : (Cantor × Cantor) × Cantor => xor r.2 r.1.1) :=
    xor_continuous.measurable.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hK : MeasurableSet K := (hm1 hA).inter ((measurable_snd.comp measurable_fst) hD)
  have h1 (s : Cantor) : ν ((fun r : Cantor × Cantor => (r,s)) ⁻¹' K) = ν (A ×ˢ D) := by
    change ν (firstTranslate s ⁻¹' (A ×ˢ D)) = ν (A ×ˢ D)
    rw [← Measure.map_apply (firstTranslate_continuous s).measurable (hA.prod hD),hν s]
  have h2 (r : Cantor × Cantor) :
      fairHaar (Prod.mk r ⁻¹' K) =
        (Prod.snd ⁻¹' D : Set (Cantor × Cantor)).indicator (fun _ => fairHaar A) r := by
    by_cases hd : r.2 ∈ D
    · have he : Prod.mk r ⁻¹' K = xor r.1 ⁻¹' A := by
        ext s
        change (xor s r.1 ∈ A ∧ r.2 ∈ D) ↔ xor r.1 s ∈ A
        simp [hd,xor_comm s r.1]
      rw [he, indicator_of_mem (show r ∈ Prod.snd ⁻¹' D from hd), ← Measure.map_apply (xor_fixed_continuous r.1).measurable hA]
      exact congrArg (fun μ : Measure Cantor => μ A)
        (InvariantsUniversality.JPCube.fairHaar_translate r.1)
    · have he : Prod.mk r ⁻¹' K = ∅ := by
        ext s
        change (xor s r.1 ∈ A ∧ r.2 ∈ D) ↔ False
        simp [hd]
      rw [he,measure_empty,indicator_of_notMem (show r ∉ Prod.snd ⁻¹' D from hd)]
  have hLeft : (ν.prod fairHaar) K = ν (A ×ˢ D) := by
    rw [Measure.prod_apply_symm hK]
    simp_rw [h1,lintegral_const,measure_univ,mul_one]
  rw [← hLeft,Measure.prod_apply hK]
  simp_rw [h2]
  rw [lintegral_indicator_const ((measurable_snd : Measurable (Prod.snd : Cantor × Cantor → Cantor)) hD) (fairHaar A),
    Measure.prod_prod,Measure.snd,Measure.map_apply measurable_snd hD]

theorem difference_identification (π : Measure (Cantor × Cantor))
    (hπ : CouplingLaw π) :
    π = Glue (π.map (Prod.snd ∘ shear)) := by
  let _ : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,hπ.1,measure_univ]⟩
  let ν := π.map shear
  let _ : IsProbabilityMeasure ν := by
    unfold ν
    infer_instance
  have hν (s : Cantor) : Measure.map (firstTranslate s) ν = ν := by
    unfold ν
    rw [Measure.map_map (firstTranslate_continuous s).measurable shear_continuous.measurable]
    have he : firstTranslate s ∘ shear = shear ∘ translate s := funext (fun p => (shear_translate s p).symm)
    rw [he, ← Measure.map_map shear_continuous.measurable (translate_continuous s).measurable, hπ.2.2 s]
  have e : ν = fairHaar.prod ν.snd := invariant_first_equals_product ν hν
  have hS : ν.snd = π.map (Prod.snd ∘ shear) :=
    Measure.map_map measurable_snd shear_continuous.measurable
  have hback : ν.map shear = π := by
    dsimp only [ν]
    rw [Measure.map_map shear_continuous.measurable shear_continuous.measurable]
    simp [Function.comp_def]
  calc
    π = ν.map shear := hback.symm
    _ = Glue (π.map (Prod.snd ∘ shear)) := by
      rw [e,hS]
      rfl

#print axioms difference_identification
#print axioms glue_isCoupling
end
end InvariantsUniversality.OpenJoining1042.Couplings


namespace InvariantsUniversality.OpenJoining1042.FairBits
open Set Function MeasureTheory TopologicalSpace
open scoped ENNReal Classical Topology BigOperators
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.OpenJoining1042.Couplings
abbrev Tape := Cantor

theorem originalFairPrefix844 (n : ℕ) (w : Fin n → Bool) :
    fairHaar {x | ∀ i : Fin n, x i = w i} = ((2 : ℝ≥0∞)^n)⁻¹ := by
  classical
  let E (w : Fin n → Bool) : Set Tape := {x | ∀ i : Fin n, x i = w i}
  have hm (w : Fin n → Bool) : MeasurableSet (E w) := by
    have heq : E w = ⋂ i : Fin n, (fun x : Tape => x i) ⁻¹' {w i} := by ext x; simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i : Fin n => (continuous_apply (i : ℕ)).measurable (measurableSet_singleton (w i))
  have htrans (v : Fin n → Bool) : fairHaar (E v) = fairHaar (E w) := by
    let a (i : ℕ) : Bool := if h : i < n then decide (v ⟨i,h⟩ ≠ w ⟨i,h⟩) else false
    let T (x : Tape) (i : ℕ) : Bool := if a i then !x i else x i
    have hT : Continuous T := by
      apply continuous_pi
      intro i
      change Continuous (fun z : Tape => if a i then !z i else z i)
      by_cases h : a i
      · simp only [h,ite_true]
        exact (continuous_of_discreteTopology (f := fun b : Bool => !b)).comp (continuous_apply i)
      · simpa [h] using (continuous_apply i : Continuous (fun z : Tape => z i))
    have ht := InvariantsUniversality.JPCube.fairHaar_translate a
    change fairHaar.map T = fairHaar at ht
    have pre : T ⁻¹' E w = E v := by
      ext x
      change (∀ i : Fin n, T x i = w i) ↔ (∀ i : Fin n, x i = v i)
      have he (i : Fin n) : T x i = w i ↔ x i = v i := by
        dsimp [T,a]
        simp only [dite_eq_left i.isLt]
        cases x i <;> cases v i <;> cases w i <;> decide
      exact forall_congr' he
    have ht' := congrArg (fun p : Measure Tape => p (E w)) ht
    rwa [Measure.map_apply hT.measurable (hm w),pre] at ht'
  have hunion : (⋃ v, E v) = univ := by
    ext x
    exact ⟨fun _ => trivial,fun _ => mem_iUnion.mpr ⟨fun i => x i,fun _ => rfl⟩⟩
  have hd : Pairwise (Disjoint on E) := by
    intro v v' hn
    apply Set.disjoint_left.mpr
    intro x hx hx'
    exact hn (funext fun i => (hx i).symm.trans (hx' i))
  have htot : 1 = (2 : ℝ≥0∞)^n * fairHaar (E w) := by
    have h := measure_iUnion (μ := fairHaar) hd hm
    rw [hunion,measure_univ,tsum_fintype] at h
    simp_rw [htrans] at h
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,Fintype.card_fin] at h
    simpa [Nat.cast_pow] using h
  have hpow : (2 : ℝ≥0∞)^n ≠ 0 := by positivity
  have hpfin : (2 : ℝ≥0∞)^n ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  change fairHaar (E w) = _
  calc
    _ = ((2 : ℝ≥0∞)^n * fairHaar (E w)) * ((2 : ℝ≥0∞)^n)⁻¹ := by
      rw [mul_comm ((2 : ℝ≥0∞)^n), ENNReal.mul_inv_cancel_right hpow hpfin]
    _ = _ := by rw [← htot,one_mul]

def bitCylinder {n : ℕ} (v : Fin n → Bool) : Set Tape := {r | ∀ i : Fin n,r i = v i}

theorem bitCylinder_isClopen {n : ℕ} (v : Fin n → Bool) : IsClopen (bitCylinder v) := by
  rw [show bitCylinder v = ⋂ i : Fin n, {r : Tape | r i = v i} by ext r; simp [bitCylinder]]
  exact isClopen_iInter_of_finite fun i => (isClopen_discrete {v i}).preimage (continuous_apply i.val)

theorem fairHaar_singleton_same (a b : Tape) : fairHaar {a} = fairHaar {b} := by
  let s := xor a b
  have hs : xor s a = b := (xor_comm s a).trans (xor_cancel a b)
  have hpre : xor s ⁻¹' ({b} : Set Tape) = {a} := by
    ext x
    constructor
    · intro hx
      change xor s x = b at hx
      change x = a
      exact (show Involutive (xor s) from xor_cancel s).injective (hx.trans hs.symm)
    · intro hx
      change x = a at hx
      subst x
      exact hs
  rw [← hpre,← Measure.map_apply (xor_fixed_continuous s).measurable (measurableSet_singleton b)]
  exact congrArg (fun μ : Measure Tape => μ {b}) (InvariantsUniversality.JPCube.fairHaar_translate s)

theorem fairHaar_atomless : NullSingletonClass fairHaar := by
  refine ⟨fun a => ?_⟩
  let u (n : ℕ) : Tape := fun k => decide (n=k)
  have hi : Injective u := by
    intro i j h
    have he := congrFun h i
    simpa [u,eq_comm] using he
  have hd : Pairwise (Disjoint on (fun n => ({u n} : Set Tape))) := by
    intro i j ne
    exact disjoint_singleton.2 (fun e => ne (hi e))
  by_contra hn
  apply measure_ne_top fairHaar (⋃ n,({u n} : Set Tape))
  rw [measure_iUnion hd (fun _ => measurableSet_singleton _)]
  exact (tsum_congr (fun n => fairHaar_singleton_same (u n) a)).trans
    (ENNReal.tsum_const_eq_top_of_ne_zero hn)

end InvariantsUniversality.OpenJoining1042.FairBits

namespace InvariantsUniversality.OpenJoining1042.DyadicPortal
open Set Function Filter MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.OpenJoining1042.FairBits
open InvariantsUniversality.OpenJoining1042.Couplings

def firstOne (n : ℕ) : Set Cantor := {a | a n = true ∧ ∀ i < n, a i = false}

theorem firstOne_as_cylinder (n : ℕ) :
    firstOne n = bitCylinder (fun i : Fin (n+1) => decide (i.val = n)) := by
  ext a
  constructor
  · intro ha i
    by_cases hi : i.val = n
    · simpa only [hi,decide_true] using ha.1
    · have hlt : i.val < n := by have := i.isLt; omega
      simpa only [hi,decide_false] using ha.2 i.val hlt
  · intro ha
    change (∀ i : Fin (n+1), a i = decide (i.val = n)) at ha
    refine ⟨?_,fun i hi => ?_⟩
    · simpa using ha ⟨n,Nat.lt_succ_self _⟩
    · simpa [ne_of_lt hi] using ha ⟨i,hi.trans (Nat.lt_succ_self n)⟩

theorem firstOne_clopen (n : ℕ) : IsClopen (firstOne n) := by
  rw [firstOne_as_cylinder]
  exact bitCylinder_isClopen _

theorem firstOne_mass (n : ℕ) : fairHaar (firstOne n) = ((2 : ℝ≥0∞)^(n+1))⁻¹ := by
  rw [firstOne_as_cylinder]
  exact originalFairPrefix844 _ _

theorem firstOne_pos (n : ℕ) : fairHaar (firstOne n) ≠ 0 := by
  rw [firstOne_mass]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

theorem firstOne_pairwise : Pairwise (Disjoint on firstOne) := by
  intro n m h
  apply Set.disjoint_left.mpr
  intro a hn hm
  change a n = true ∧ ∀ i < n, a i = false at hn
  change a m = true ∧ ∀ i < m, a i = false at hm
  rcases lt_or_gt_of_ne h with hlt | hgt
  · exact nomatch (hn.1.symm.trans (hm.2 n hlt))
  · exact nomatch (hm.1.symm.trans (hn.2 m hgt))

theorem firstOne_cover :
    (⋃ n, firstOne n) = ({fun _ : ℕ => false} : Set Cantor)ᶜ := by
  ext a
  constructor
  · rintro h he
    obtain ⟨n,h⟩ := mem_iUnion.mp h
    have he' : a = fun _ : ℕ => false := he
    have hn : a n = false := congrFun he' n
    exact Bool.false_ne_true (hn.symm.trans h.1)
  · intro h
    have ha : ∃ n, a n = true := by
      by_contra hn
      apply h
      exact funext fun n => by
        cases he : a n with
        | false => rfl
        | true => exact (hn ⟨n,he⟩).elim
    exact mem_iUnion.mpr ⟨Nat.find ha,Nat.find_spec ha,fun i hi => by
      cases he : a i with
      | false => rfl
      | true => exact (Nat.find_min ha hi he).elim⟩

theorem prob_full_iff_compl_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {U : Set X} (hU : MeasurableSet U) : μ U = 1 ↔ μ Uᶜ = 0 := by
  rw [measure_compl hU (measure_ne_top μ U),measure_univ,tsub_eq_zero_iff_le]
  exact ⟨fun h => h.ge,fun h => le_antisymm ((measure_mono (Set.subset_univ U)).trans_eq measure_univ) h⟩

theorem measure_firstOne_cover : fairHaar (⋃ n, firstOne n) = 1 := by
  rw [firstOne_cover]
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  exact (prob_full_iff_compl_zero fairHaar ((measurableSet_singleton _).compl)).mpr
    (by rw [compl_compl,measure_singleton])

def Portal (U : ℕ → Set Cantor) : Set (Cantor × Cantor) :=
  shear ⁻¹' (⋃ n, firstOne n ×ˢ U n)

theorem portal_open (U : ℕ → Set Cantor) (hU : ∀ n, IsOpen (U n)) : IsOpen (Portal U) :=
  (isOpen_iUnion fun n => (firstOne_clopen n).isOpen.prod (hU n)).preimage shear_continuous

theorem portal_pair_measure (χ : Measure Cantor) [IsProbabilityMeasure χ]
    (U : ℕ → Set Cantor) (hU : ∀ n, MeasurableSet (U n)) :
    Glue χ (Portal U) = ∑' n, fairHaar (firstOne n) * χ (U n) := by
  have hA : MeasurableSet (⋃ n, firstOne n ×ˢ U n) :=
    MeasurableSet.iUnion fun n => (firstOne_clopen n).isOpen.measurableSet.prod (hU n)
  have hPortal : MeasurableSet (Portal U) := hA.preimage shear_continuous.measurable
  rw [Glue,Measure.map_apply shear_continuous.measurable hPortal]
  have he : shear ⁻¹' Portal U = ⋃ n, firstOne n ×ˢ U n := by
    ext p
    simp only [Portal,mem_preimage,shear_shear]
  rw [he,measure_iUnion]
  · simp only [Measure.prod_prod]
  · intro n m h
    apply Set.disjoint_left.mpr
    intro p hp hq
    exact Set.disjoint_left.mp (firstOne_pairwise h) hp.1 hq.1
  · exact fun n => (firstOne_clopen n).isOpen.measurableSet.prod (hU n)

theorem portal_full (χ : Measure Cantor) [IsProbabilityMeasure χ]
    (U : ℕ → Set Cantor) (hU : ∀ n, MeasurableSet (U n)) :
    Glue χ (Portal U) = 1 ↔ χ (⋂ n, U n) = 1 := by
  have hu : MeasurableSet (⋂ n, U n) := MeasurableSet.iInter hU
  have hA : MeasurableSet (Portal U) := (MeasurableSet.iUnion
    fun n => (firstOne_clopen n).isOpen.measurableSet.prod (hU n)).preimage shear_continuous.measurable
  constructor
  · intro h
    have harm := (prob_full_iff_compl_zero (Glue χ) hA).mp h
    apply (prob_full_iff_compl_zero χ hu).mpr
    rw [compl_iInter]
    apply measure_iUnion_null
    intro n
    have hset : shear ⁻¹' (firstOne n ×ˢ (U n)ᶜ) ⊆ (Portal U)ᶜ := by
      intro p hp hIn
      obtain ⟨m,hm⟩ := mem_iUnion.mp hIn
      by_cases hm' : n = m
      · exact hp.2 (hm' ▸ hm.2)
      · exact Set.disjoint_left.mp (firstOne_pairwise hm') hp.1 hm.1
    have hz := measure_mono_null hset harm
    have hm : MeasurableSet (firstOne n ×ˢ (U n)ᶜ) :=
      (firstOne_clopen n).isOpen.measurableSet.prod (hU n).compl
    have he : shear ⁻¹' (shear ⁻¹' (firstOne n ×ˢ (U n)ᶜ)) = firstOne n ×ˢ (U n)ᶜ := by
      ext p; simp only [mem_preimage,shear_shear]
    rw [Glue,Measure.map_apply shear_continuous.measurable (hm.preimage shear_continuous.measurable),
      he,Measure.prod_prod] at hz
    exact (mul_eq_zero.mp hz).resolve_left (firstOne_pos n)
  · intro h
    have hU1 (n : ℕ) : χ (U n) = 1 :=
      le_antisymm ((measure_mono (subset_univ _)).trans_eq measure_univ)
        (h ▸ measure_mono (iInter_subset U n))
    rw [portal_pair_measure χ U hU]
    simp_rw [hU1,mul_one]
    rw [← measure_iUnion firstOne_pairwise (fun n => (firstOne_clopen n).isOpen.measurableSet),
      measure_firstOne_cover]

#print axioms portal_full
#print axioms portal_pair_measure
end InvariantsUniversality.OpenJoining1042.DyadicPortal
namespace InvariantsUniversality.OpenJoining1042.SupportedPick
open Set Function TopologicalSpace MeasureTheory
open scoped Classical ENNReal Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.DyadicPortal

abbrev Word := List Bool

def pad (w : Word) : Bits := fun i => (w[i]?).getD false
def cyl (w : Word) : Set Bits := PiNat.cylinder (pad w) w.length

theorem cyl_clopen (w : Word) : IsClopen (cyl w) := by
  refine ⟨?_,PiNat.isOpen_cylinder (fun _ => Bool) _ _⟩
  have he : cyl w = ⋂ (i : ℕ) (_ : i < w.length), {d : Bits | d i = pad w i} := by
    ext d
    simp [cyl,PiNat.mem_cylinder_iff]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_apply i)

theorem pad_cyl (w : Word) : pad w ∈ cyl w := PiNat.self_mem_cylinder _ _

def trunc (d : Bits) (n : ℕ) : Word := List.ofFn fun i : Fin n => d i

theorem trunc_cyl (d : Bits) (n : ℕ) : cyl (trunc d n) = PiNat.cylinder d n := by
  have len : (trunc d n).length = n := by simp [trunc]
  change PiNat.cylinder (pad (trunc d n)) (trunc d n).length = _
  rw [len]
  apply PiNat.mem_cylinder_iff_eq.mp
  intro i hi
  have h' : i < (trunc d n).length := len.symm ▸ hi
  change ((trunc d n)[i]?).getD false = d i
  rw [List.getElem?_eq_getElem h',Option.getD_some]
  simp only [trunc,List.getElem_ofFn]

theorem cyl_nil : cyl [] = univ := PiNat.cylinder_zero _

theorem tube_of_compact {X : Type*} [TopologicalSpace X]
    {W : Set (X × Bits)} (hW : IsOpen W) {K : Set Bits} (hK : IsCompact K) :
    IsOpen {x : X | K ⊆ {d | (x,d) ∈ W}} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hin : ({x} : Set X) ×ˢ K ⊆ W := by
    rintro ⟨z,d⟩ ⟨hz,hd⟩
    change z = x at hz
    subst z
    exact hx hd
  obtain ⟨U,V,hU,_,hxU,hKV,hsub⟩ := generalized_tube_lemma isCompact_singleton hK hW hin
  exact Filter.mem_of_superset (hU.mem_nhds (hxU rfl)) (fun z hz d hd => hsub ⟨hz,hKV hd⟩)

theorem exists_cyl_refinement {W : Set Bits} (hW : IsOpen W) {d : Bits} (hd : d ∈ W) (n : ℕ) :
    ∃ w : Word, n ≤ w.length ∧ d ∈ cyl w ∧ cyl w ⊆ W := by
  obtain ⟨_,⟨d',m,rfl⟩,hmem,hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hd hW
  refine ⟨trunc d (max n m),by simp [trunc],?_⟩
  rw [trunc_cyl]
  have hEq : PiNat.cylinder d m = PiNat.cylinder d' m := PiNat.mem_cylinder_iff_eq.mp hmem
  exact ⟨PiNat.self_mem_cylinder _ _,
    (PiNat.cylinder_anti d (le_max_right n m)).trans (hEq.symm ▸ hsub)⟩

def wordAt (n : ℕ) : Word := (Encodable.decode n).getD []

@[simp] theorem wordAt_encode (w : Word) : wordAt (Encodable.encode w) = w := by
  simp [wordAt]

section Pick
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def PickProperty (U : ℕ → Set (X × Bits)) (μ : X → Measure Bits)
    (x : X) (n : ℕ) (p w : Word) : Prop :=
  n + 1 ≤ w.length ∧ cyl w ⊆ cyl p ∧ cyl w ⊆ {d | (x,d) ∈ U n} ∧ 0 < μ x (cyl w)

noncomputable def next (U : ℕ → Set (X × Bits)) (μ : X → Measure Bits)
    (x : X) (n : ℕ) (p : Word) : Word :=
  wordAt (firstNat (fun j => PickProperty U μ x n p (wordAt j)))

theorem pickProperty_borel (U : ℕ → Set (X × Bits)) (hU : ∀ n, IsOpen (U n))
    (μ : X → Measure Bits) (hμ : Measurable μ) (n : ℕ) (p w : Word) :
    MeasurableSet {x | PickProperty U μ x n p w} := by
  have hTube : IsOpen {x : X | cyl w ⊆ {d | (x,d) ∈ U n}} :=
    tube_of_compact (hU n) (cyl_clopen w).isClosed.isCompact
  have hPos : MeasurableSet {x : X | 0 < μ x (cyl w)} :=
    measurableSet_lt measurable_const ((Measure.measurable_coe (cyl_clopen w).isOpen.measurableSet).comp hμ)
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (hTube.measurableSet.inter hPos))

theorem next_fiber (U : ℕ → Set (X × Bits)) (hU : ∀ n, IsOpen (U n))
    (μ : X → Measure Bits) (hμ : Measurable μ) (n : ℕ) (p w : Word) :
    MeasurableSet {x | next U μ x n p = w} := by
  have he : {x | next U μ x n p = w} =
      ⋃ (k : ℕ) (_ : wordAt k = w),
        {x : X | firstNat (fun j => PickProperty U μ x n p (wordAt j)) = k} := by
    ext x
    simp only [mem_iUnion,mem_ofPred_eq,next]
    exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,h'⟩ => h'.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ =>
    firstNat_fiber _ (fun j => pickProperty_borel U hU μ hμ n p (wordAt j)) k

omit [MeasurableSpace X] [BorelSpace X] in
theorem next_works (U : ℕ → Set (X × Bits)) (hU : ∀ n, IsOpen (U n))
    (μ : X → Measure Bits) [∀ x, IsProbabilityMeasure (μ x)] (x : X) (n : ℕ) (p : Word)
    (hp : 0 < μ x (cyl p)) (hFull : μ x {d | (x,d) ∈ U n} = 1) :
    PickProperty U μ x n p (next U μ x n p) := by
  let W := {d | (x,d) ∈ U n}
  have hW : IsOpen W := (hU n).preimage (continuous_const.prodMk continuous_id)
  have hNull : μ x Wᶜ = 0 := (prob_full_iff_compl_zero (μ x) hW.measurableSet).mp hFull
  let I := {w : Word // n + 1 ≤ w.length ∧ cyl w ⊆ cyl p ∧ cyl w ⊆ W}
  have hcover : cyl p ∩ W ⊆ ⋃ w : I, cyl w.val := by
    intro d hd
    obtain ⟨w,hlen,hm,hs⟩ := exists_cyl_refinement ((cyl_clopen p).isOpen.inter hW) hd (n+1)
    exact mem_iUnion.mpr ⟨⟨w,hlen,hs.trans inter_subset_left,hs.trans inter_subset_right⟩,hm⟩
  have hEx : ∃ w : I, 0 < μ x (cyl w.val) := by
    by_contra h
    have hzero : μ x (⋃ w : I, cyl w.val) = 0 :=
      measure_iUnion_null fun w => nonpos_iff_eq_zero.mp (not_lt.mp (fun h' => h ⟨w,h'⟩))
    have hz : μ x (cyl p ∩ W) = 0 := measure_mono_null hcover hzero
    have he : cyl p ⊆ (cyl p ∩ W) ∪ Wᶜ := fun d hd => by
      by_cases hw : d ∈ W
      · exact Or.inl ⟨hd,hw⟩
      · exact Or.inr hw
    have hz' : μ x (cyl p) ≤ μ x (cyl p ∩ W) + μ x Wᶜ :=
      (measure_mono (μ := μ x) he).trans (measure_union_le _ _)
    simp only [hz,hNull,add_zero] at hz'
    exact (not_lt_of_ge hz') hp
  obtain ⟨⟨w,hlen,hsub,hWsub⟩,hPos⟩ := hEx
  have he : ∃ j, PickProperty U μ x n p (wordAt j) := by
    refine ⟨Encodable.encode w,?_⟩
    rw [wordAt_encode]
    exact ⟨hlen,hsub,hWsub,hPos⟩
  exact firstNat_spec he

noncomputable def itinerary (U : ℕ → Set (X × Bits)) (μ : X → Measure Bits)
    (x : X) : ℕ → Word
  | 0 => []
  | n + 1 => next U μ x n (itinerary U μ x n)

theorem itinerary_fiber (U : ℕ → Set (X × Bits)) (hU : ∀ n, IsOpen (U n))
    (μ : X → Measure Bits) (hμ : Measurable μ) (n : ℕ) (w : Word) :
    MeasurableSet {x | itinerary U μ x n = w} := by
  induction n generalizing w with
  | zero =>
    change MeasurableSet {x : X | [] = w}
    exact MeasurableSet.const _
  | succ n ih =>
    have he : {x | itinerary U μ x (n+1) = w} =
        ⋃ p : Word, {x | itinerary U μ x n = p} ∩ {x | next U μ x n p = w} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, itinerary]
      exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,hp,h⟩ => hp.symm ▸ h⟩
    rw [he]
    exact MeasurableSet.iUnion fun p => (ih p).inter (next_fiber U hU μ hμ n p w)

/-- With an open test at each stage, a Borel field of full probability has a
literal Borel point trace. The intersection is tested by clopen compact words,
so no probability-measure space needs to be coded into syntax. -/
theorem choose_from_Gdelta_full (U : ℕ → Set (X × Bits)) (hU : ∀ n, IsOpen (U n))
    (μ : X → Measure Bits) [∀ x, IsProbabilityMeasure (μ x)] (hμ : Measurable μ)
    (hFull : ∀ x n, μ x {d | (x,d) ∈ U n} = 1) :
    ∃ y : X → Bits, Measurable y ∧ ∀ x n, (x,y x) ∈ U n := by
  let C (x : X) (n : ℕ) := itinerary U μ x n
  have hp (x : X) (n : ℕ) : 0 < μ x (cyl (C x n)) := by
    induction n with
    | zero => simp [C,itinerary,cyl_nil,measure_univ]
    | succ n ih =>
      exact (next_works U hU μ x n (C x n) ih (hFull x n)).2.2.2
  have hs (x : X) (n : ℕ) : PickProperty U μ x n (C x n) (C x (n+1)) :=
    next_works U hU μ x n (C x n) (hp x n) (hFull x n)
  have nested (x : X) : Antitone (fun n => cyl (C x n)) :=
    antitone_nat_of_succ_le (fun n => (hs x n).2.1)
  let y (x : X) (i : ℕ) := pad (C x (i+1)) i
  have hy : Measurable y := by
    refine measurable_pi_iff.mpr fun i => measurable_to_countable' fun b => ?_
    have he : {x | y x i = b} =
        ⋃ (w : Word) (_ : pad w i = b), {x | C x (i+1) = w} := by
      ext x
      simp only [mem_ofPred_eq,mem_iUnion,y]
      exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨_,h,hw⟩ => hw.symm ▸ h⟩
    change MeasurableSet {x | y x i = b}
    rw [he]
    exact MeasurableSet.iUnion fun w => MeasurableSet.iUnion fun _ =>
      itinerary_fiber U hU μ hμ (i+1) w
  refine ⟨y,hy,fun x n => (hs x n).2.2.1 ?_⟩
  intro i hi
  change pad (C x (i+1)) i = pad (C x (n+1)) i
  let k := max (i+1) (n+1)
  have h1 : pad (C x k) ∈ cyl (C x (i+1)) := nested x (le_max_left _ _) (pad_cyl _)
  have h2 : pad (C x k) ∈ cyl (C x (n+1)) := nested x (le_max_right _ _) (pad_cyl _)
  have hi' : i < (C x (i+1)).length := lt_of_lt_of_le (Nat.lt_succ_self i) (hs x i).1
  exact (h1 i hi').symm.trans (h2 i hi)

#print axioms choose_from_Gdelta_full
end Pick
end InvariantsUniversality.OpenJoining1042.SupportedPick
namespace InvariantsUniversality.OpenJoining1042.ArbitraryOpen
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.Couplings
open InvariantsUniversality.OpenJoining1042.DyadicPortal
open InvariantsUniversality.OpenJoining1042.SupportedPick

section MeasurableLaw

theorem glue_measurable {X : Type*} [MeasurableSpace X] (χ : X → Measure Cantor)
    [∀ x, IsProbabilityMeasure (χ x)] (hχ : Measurable χ) :
    Measurable (fun x => Glue (χ x)) := by
  let C (x : X) : ProbabilityMeasure Cantor := ⟨χ x,inferInstance⟩
  have hC : Measurable C := hχ.subtype_mk
  exact (Measure.measurable_map shear shear_continuous.measurable).comp
    (ProbabilityMeasure.measurable_fun_prod.comp
      ((measurable_const : Measurable (fun _ : X => (⟨fairHaar,inferInstance⟩ : ProbabilityMeasure Cantor))).prodMk hC))

theorem glue_dirac_measurable {X : Type*} [MeasurableSpace X] (p : X → Cantor)
    (hp : Measurable p) : Measurable (fun x => Glue (Measure.dirac (p x))) :=
  glue_measurable _ (Measure.measurable_dirac.comp hp)

noncomputable def Diff (π : Measure (Cantor × Cantor)) : Measure Cantor :=
  π.map (Prod.snd ∘ shear)

theorem diff_measurable : Measurable Diff :=
  Measure.measurable_map _ (measurable_snd.comp shear_continuous.measurable)

instance (π : Measure (Cantor × Cantor)) [IsProbabilityMeasure π] : IsProbabilityMeasure (Diff π) :=
  by unfold Diff; infer_instance

end MeasurableLaw

section Sections
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def GoodInput (P : Set (X × (Cantor × Cantor))) (x : X) (d : Cantor) : Set Cantor :=
  {a | (x,shear (a,d)) ∈ P}

def good (P : Set (X × (Cantor × Cantor))) (x : X) (d : Cantor) : Prop :=
  fairHaar (GoodInput P x d) = 1

omit [MeasurableSpace X] [BorelSpace X] in
theorem goodInput_open (P : Set (X × (Cantor × Cantor))) (hP : IsOpen P)
    (x : X) (d : Cantor) : IsOpen (GoodInput P x d) :=
  hP.preimage (continuous_const.prodMk (shear_continuous.comp (continuous_id.prodMk continuous_const)))

theorem compact_inside_open_large (U : Set Cantor) (hU : IsOpen U) (a : ℝ≥0∞)
    (ha : a < fairHaar U) : ∃ K : Set Cantor, IsCompact K ∧ K ⊆ U ∧ a < fairHaar K := by
  let E (i : ℕ) : Set Cantor := if cyl (wordAt i) ⊆ U then cyl (wordAt i) else ∅
  have he : (⋃ i, E i) = U := by
    ext d
    constructor
    · intro hd
      obtain ⟨i,hi⟩ := mem_iUnion.mp hd
      by_cases h : cyl (wordAt i) ⊆ U
      · exact h (by simpa only [E,ite_eq_left h] using hi)
      · simp [E,h] at hi
    · intro hd
      obtain ⟨w,_,hD,hSub⟩ := exists_cyl_refinement hU hd 0
      exact mem_iUnion.mpr ⟨Encodable.encode w,by simpa [E,hSub] using hD⟩
  let K (n : ℕ) := ⋃ (i : ℕ) (_ : i ≤ n), E i
  have hK (n : ℕ) : K n = ⋃ i : Fin (n+1), E i.val := by
    ext d
    simp only [K,mem_iUnion]
    exact ⟨fun ⟨i,hi,hd⟩ => ⟨⟨i,by omega⟩,hd⟩,fun ⟨i,hi⟩ => ⟨i.val,by omega,hi⟩⟩
  have hKcl (n : ℕ) : IsClopen (K n) := by
    rw [hK]
    apply isClopen_iUnion_of_finite
    intro i
    by_cases h : cyl (wordAt i.val) ⊆ U
    · simpa only [E,ite_eq_left h] using cyl_clopen (wordAt i.val)
    · simpa only [E,ite_eq_right h] using (isClopen_empty : IsClopen (∅ : Set Cantor))
  have hKmono : Monotone K := by
    intro k l h d hd
    obtain ⟨i,hi⟩ := mem_iUnion.mp hd
    obtain ⟨hle,hi'⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hle.trans h,hi'⟩⟩
  have hUnion : (⋃ n, K n) = U := by
    rw [← he]
    ext d
    simp only [K,mem_iUnion]
    exact ⟨fun ⟨_,i,_,hd⟩ => ⟨i,hd⟩,fun ⟨i,hd⟩ => ⟨i,i,le_rfl,hd⟩⟩
  have hsub (n : ℕ) : K n ⊆ U := fun _ hd => hUnion ▸ mem_iUnion.mpr ⟨n,hd⟩
  have heq : fairHaar U = ⨆ n, fairHaar (K n) := hUnion ▸ hKmono.measure_iUnion
  rw [heq] at ha
  obtain ⟨n,hn⟩ := lt_iSup_iff.mp ha
  exact ⟨K n,(hKcl n).isClosed.isCompact,hsub n,hn⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem goodInput_threshold_open (P : Set (X × (Cantor × Cantor))) (hP : IsOpen P)
    (r : ℝ≥0∞) : IsOpen {p : X × Cantor | r < fairHaar (GoodInput P p.1 p.2)} := by
  let V : Set ((X × Cantor) × Cantor) := {p | (p.1.1,shear (p.2,p.1.2)) ∈ P}
  have hV : IsOpen V := hP.preimage ((continuous_fst.comp continuous_fst).prodMk
    (shear_continuous.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨K,hK,hsub,hLarge⟩ := compact_inside_open_large _
    (goodInput_open P hP p.1 p.2) r hp
  have hO := tube_of_compact hV hK
  exact Filter.mem_of_superset (hO.mem_nhds hsub) (fun q hq =>
    hLarge.trans_le (measure_mono hq))

def rationalAt (n : ℕ) : ℚ := (Encodable.decode n).getD 0

theorem rationalAt_surj : Surjective rationalAt :=
  fun r => ⟨Encodable.encode r,by simp [rationalAt]⟩

noncomputable def GoodTest (P : Set (X × (Cantor × Cantor))) (n : ℕ) : Set (X × Cantor) :=
  if 0 ≤ rationalAt n ∧ rationalAt n < 1
  then {p | ENNReal.ofReal (rationalAt n : ℝ) < fairHaar (GoodInput P p.1 p.2)}
  else univ

omit [MeasurableSpace X] [BorelSpace X] in
theorem goodTest_open (P : Set (X × (Cantor × Cantor))) (hP : IsOpen P) (n : ℕ) :
    IsOpen (GoodTest P n) := by
  unfold GoodTest
  split
  · exact goodInput_threshold_open P hP _
  · exact isOpen_univ

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem good_iff_all (P : Set (X × (Cantor × Cantor))) (x : X) (d : Cantor) :
    good P x d ↔ ∀ n, (x,d) ∈ GoodTest P n := by
  let m := fairHaar (GoodInput P x d)
  have hfin : m ≠ ∞ := measure_ne_top _ _
  have hle : m ≤ 1 := (measure_mono (subset_univ _)).trans_eq measure_univ
  constructor
  · intro h n
    unfold GoodTest
    split
    · rename_i hRat
      change ENNReal.ofReal (rationalAt n : ℝ) < m
      rw [show m = 1 from h]
      exact ENNReal.ofReal_lt_one.mpr (by exact_mod_cast hRat.2)
    · trivial
  · intro h
    change m = 1
    by_contra hn
    have hlt : m < 1 := lt_of_le_of_ne hle hn
    have hReal : m.toReal < 1 := by
      simpa only [ENNReal.toReal_one] using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hlt
    obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hReal
    obtain ⟨n,rfl⟩ := rationalAt_surj q
    have hnRat : 0 ≤ rationalAt n ∧ rationalAt n < 1 := by
      exact ⟨by exact_mod_cast ENNReal.toReal_nonneg.trans hq₁.le, by exact_mod_cast hq₂⟩
    have hv := h n
    rw [GoodTest,ite_eq_left hnRat] at hv
    exact (not_lt_of_ge ((ENNReal.ofReal_toReal hfin).symm.trans_le
      (ENNReal.ofReal_le_ofReal hq₁.le))) hv

theorem good_borel (P : Set (X × (Cantor × Cantor))) (hP : IsOpen P) :
    MeasurableSet {p : X × Cantor | good P p.1 p.2} := by
  rw [show {p : X × Cantor | good P p.1 p.2} = ⋂ n, GoodTest P n by
    ext p
    exact (good_iff_all P p.1 p.2).trans mem_iInter.symm]
  exact MeasurableSet.iInter fun n => (goodTest_open P hP n).measurableSet

theorem full_event_iff_good_ae (P : Set (X × (Cantor × Cantor))) (hP : IsOpen P)
    (χ : Measure Cantor) [IsProbabilityMeasure χ] (x : X) :
    Glue χ {r | (x,r) ∈ P} = 1 ↔ ∀ᵐ d ∂χ, good P x d := by
  let E : Set (Cantor × Cantor) := {r | (x,r) ∈ P}
  let D : Set (Cantor × Cantor) := shear ⁻¹' E
  have hE : MeasurableSet E := hP.measurableSet.preimage (measurable_const.prodMk measurable_id)
  have hD : MeasurableSet D := hE.preimage shear_continuous.measurable
  change Glue χ E = 1 ↔ _
  rw [Glue,Measure.map_apply shear_continuous.measurable hE]
  change (fairHaar.prod χ) D = 1 ↔ _
  rw [prob_full_iff_compl_zero _ hD, Measure.prod_apply_symm hD.compl,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right (μ := fairHaar) hD.compl)]
  constructor
  · intro h
    filter_upwards [h] with d hd
    change fairHaar (GoodInput P x d)ᶜ = 0 at hd
    exact (prob_full_iff_compl_zero _ (goodInput_open P hP x d).measurableSet).mpr hd
  · intro h
    filter_upwards [h] with d hd
    change fairHaar (GoodInput P x d)ᶜ = 0
    exact (prob_full_iff_compl_zero _ (goodInput_open P hP x d).measurableSet).mp hd

theorem law_exists_iff_point_exists (P : Set (X × (Cantor × Cantor))) (hP : IsOpen P) (x : X) :
    (∃ π : Measure (Cantor × Cantor), CouplingLaw π ∧ π {r | (x,r) ∈ P} = 1) ↔
      ∃ d : Cantor, good P x d := by
  constructor
  · rintro ⟨π,hπ,hm⟩
    let _ : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,hπ.1,measure_univ]⟩
    have hRep : π = Glue (Diff π) := difference_identification π hπ
    have hae := (full_event_iff_good_ae P hP (Diff π) x).mp (hRep ▸ hm)
    exact hae.exists
  · rintro ⟨d,hd⟩
    refine ⟨Glue (Measure.dirac d),glue_isCoupling _,(full_event_iff_good_ae P hP _ _).mpr ?_⟩
    exact (ae_dirac_iff (good_borel P hP |>.preimage (measurable_const.prodMk measurable_id))).mpr hd

theorem law_field_iff_point_field (P : Set (X × (Cantor × Cantor))) (hP : IsOpen P) :
    (∃ π : X → Measure (Cantor × Cantor), Measurable π ∧
      ∀ x, CouplingLaw (π x) ∧ π x {r | (x,r) ∈ P} = 1) ↔
      ∃ d : X → Cantor, Measurable d ∧ ∀ x, good P x (d x) := by
  constructor
  · rintro ⟨π,hπ,h⟩
    let _ : ∀ x : X, IsProbabilityMeasure (π x) := fun x =>
      ⟨by rw [← Measure.fst_univ,(h x).1.1,measure_univ]⟩
    let χ (x : X) := Diff (π x)
    let _ : ∀ x : X, IsProbabilityMeasure (χ x) := fun x =>
      inferInstanceAs (IsProbabilityMeasure (Diff (π x)))
    have hm : Measurable χ := diff_measurable.comp hπ
    have hf (x : X) : ∀ᵐ d ∂χ x, good P x d :=
      (full_event_iff_good_ae P hP (χ x) x).mp (difference_identification (π x) (h x).1 ▸ (h x).2)
    have hu (x : X) (n : ℕ) : χ x {d | (x,d) ∈ GoodTest P n} = 1 := by
      have hS : MeasurableSet {d | (x,d) ∈ GoodTest P n} :=
        (goodTest_open P hP n).measurableSet.preimage (measurable_const.prodMk measurable_id)
      rw [prob_full_iff_compl_zero (χ x) hS]
      exact ae_iff.mp ((hf x).mono (fun d hd => (good_iff_all P x d).mp hd n))
    obtain ⟨g,hg,hgU⟩ := choose_from_Gdelta_full (GoodTest P) (goodTest_open P hP) χ hm hu
    exact ⟨g,hg,fun x => (good_iff_all P x (g x)).mpr (hgU x)⟩
  · rintro ⟨d,hd,h⟩
    refine ⟨fun x => Glue (Measure.dirac (d x)),glue_dirac_measurable d hd,
      fun x => ⟨glue_isCoupling _,(full_event_iff_good_ae P hP _ _).mpr ?_⟩⟩
    exact (ae_dirac_iff ((good_borel P hP).preimage (measurable_const.prodMk measurable_id))).mpr (h x)

#print axioms good_iff_all
#print axioms law_field_iff_point_field
end Sections
end InvariantsUniversality.OpenJoining1042.ArbitraryOpen
namespace InvariantsUniversality.OpenJoining1042.OneHot
open Set Function TopologicalSpace MeasureTheory
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.Packing

def oneHotIn (z : Baire) : Bits :=
  fun i => decide (z (Nat.unpair i).1 = (Nat.unpair i).2)

noncomputable def oneHotOut (d : Bits) : Baire :=
  fun n => firstNat (fun k => d (Nat.pair n k) = true)

theorem oneHotIn_continuous : Continuous oneHotIn := by
  apply continuous_pi
  intro i
  let op (n : ℕ) : Bool := decide (n = (Nat.unpair i).2)
  have hop : Continuous op := continuous_of_discreteTopology
  have he : Continuous (Function.eval (Nat.unpair i).1 : Baire → ℕ) := continuous_apply _
  change Continuous (op ∘ (Function.eval (Nat.unpair i).1 : Baire → ℕ))
  exact hop.comp he

theorem oneHotOut_measurable : Measurable oneHotOut := by
  apply measurable_pi_iff.mpr
  intro n
  apply measurable_to_countable'
  intro k
  exact firstNat_fiber _ (fun i => (measurable_pi_apply (Nat.pair n i) :
    Measurable (fun d : Bits => d (Nat.pair n i))) (measurableSet_singleton true)) k

theorem oneHotOut_in (z : Baire) : oneHotOut (oneHotIn z) = z := by
  funext n
  have h : ∃ k, oneHotIn z (Nat.pair n k) = true := ⟨z n,by simp [oneHotIn]⟩
  have he := firstNat_spec h
  have hh : z n = oneHotOut (oneHotIn z) n := by
    simpa only [oneHotIn,Nat.unpair_pair,decide_eq_true_eq,oneHotOut] using he
  exact hh.symm

def HasMark (n : ℕ) (d : Bits) : Prop := ∃ k : ℕ, d (Nat.pair n k) = true
def NoConflict (n k l : ℕ) (d : Bits) : Prop :=
  d (Nat.pair n k) = true → d (Nat.pair n l) = true → k = l

theorem hasMark_opens (n : ℕ) : IsOpen {d : Bits | HasMark n d} := by
  rw [show {d : Bits | HasMark n d} = ⋃ k, {d : Bits | d (Nat.pair n k) = true} by
    ext d; simp [HasMark]]
  apply isOpen_iUnion
  intro k
  change IsOpen ((fun d : Bits => d (Nat.pair n k)) ⁻¹' {true})
  exact (isOpen_discrete _).preimage (continuous_apply _)

theorem noConflict_clopen (n k l : ℕ) : IsClopen {d : Bits | NoConflict n k l d} :=
  clopen_implication ((isClopen_discrete {true}).preimage (continuous_apply _))
    (clopen_implication ((isClopen_discrete {true}).preimage (continuous_apply _)) (constant_clopen (k = l)))

theorem hasMark_in (z : Baire) (n : ℕ) : HasMark n (oneHotIn z) :=
  ⟨z n,by simp [oneHotIn]⟩

theorem noConflict_in (z : Baire) (n k l : ℕ) : NoConflict n k l (oneHotIn z) := by
  simp only [NoConflict,oneHotIn,Nat.unpair_pair,decide_eq_true_eq]
  exact fun h h' => h.symm.trans h'

theorem oneHotOut_mark {d : Bits} {n k : ℕ} (h : HasMark n d)
    (hC : ∀ i j, NoConflict n i j d) (hk : d (Nat.pair n k) = true) :
    oneHotOut d n = k :=
  hC _ _ (firstNat_spec h) hk

def Fits (w : Address) (d : Bits) : Prop :=
  ∀ i : Fin w.length, d (Nat.pair i.val w[i]) = true

theorem fits_clopen (w : Address) : IsClopen {d : Bits | Fits w d} := by
  rw [show {d : Bits | Fits w d} =
      ⋂ i : Fin w.length, {d : Bits | d (Nat.pair i.val w[i]) = true} by ext d; simp [Fits]]
  exact isClopen_iInter_of_finite fun _ => (isClopen_discrete {true}).preimage (continuous_apply _)

theorem fits_in (z : Baire) (n : ℕ) : Fits (finitePrefix z n) (oneHotIn z) := by
  intro i
  change oneHotIn z (Nat.pair i.val (List.get (finitePrefix z n) i)) = true
  have hNat : i.val < (finitePrefix z n).length := i.isLt
  have heNat : (finitePrefix z n)[i.val]'hNat = z i.val := by
    simp only [finitePrefix,List.getElem_ofFn]
  have he : List.get (finitePrefix z n) i = z i.val := by
    rw [List.get_eq_getElem]
    exact heNat
  rw [he]
  simp [oneHotIn]

theorem fits_out {w : Address} {d : Bits} (hM : ∀ i, HasMark i d)
    (hC : ∀ i k l, NoConflict i k l d) (hw : Fits w d) :
    finitePrefix (oneHotOut d) w.length = w := by
  apply List.ext_getElem
  · simp [finitePrefix]
  · intro i hi₁ hi₂
    simpa only [finitePrefix,List.getElem_ofFn,Fin.getElem_fin] using oneHotOut_mark (hM i) (hC i) (hw ⟨i,hi₂⟩)

def tests {X : Type*} (T : X → RootedTree) (x : X) (n : ℕ) : Set Bits :=
  if n % 3 = 0 then {d | HasMark (n / 3) d}
  else if n % 3 = 1 then
    {d | NoConflict (Nat.unpair (n/3)).1 (Nat.unpair (Nat.unpair (n/3)).2).1
      (Nat.unpair (Nat.unpair (n/3)).2).2 d}
  else {d | ∃ w : Address, w.length = n / 3 ∧ w ∈ (T x).carrier ∧ Fits w d}

theorem tests_open_joint {X : Type*} [TopologicalSpace X] (T : X → RootedTree)
    (hT : ∀ w, IsClopen {x | w ∈ (T x).carrier}) (n : ℕ) :
    IsOpen {p : X × Bits | p.2 ∈ tests T p.1 n} := by
  unfold tests
  by_cases h0 : n % 3 = 0
  · simp only [ite_eq_left h0]
    change IsOpen ((Prod.snd : X × Bits → Bits) ⁻¹' {d | HasMark (n / 3) d})
    exact (hasMark_opens _).preimage continuous_snd
  · by_cases h1 : n % 3 = 1
    · simp only [ite_eq_right h0,ite_eq_left h1]
      let J := (Nat.unpair (n/3)).1
      let K := (Nat.unpair (Nat.unpair (n/3)).2).1
      let L := (Nat.unpair (Nat.unpair (n/3)).2).2
      change IsOpen ((Prod.snd : X × Bits → Bits) ⁻¹' {d | NoConflict J K L d})
      exact (noConflict_clopen _ _ _).isOpen.preimage continuous_snd
    · simp only [ite_eq_right h0,ite_eq_right h1]
      rw [show {p : X × Bits | p.2 ∈ {d | ∃ w : Address, w.length = n/3 ∧ w ∈ (T p.1).carrier ∧ Fits w d}} =
        ⋃ (w : Address) (_ : w.length = n/3), {x : X | w ∈ (T x).carrier} ×ˢ {d : Bits | Fits w d} by
          ext p
          constructor
          · rintro ⟨w,hl,hT,hf⟩
            exact mem_iUnion.mpr ⟨w,mem_iUnion.mpr ⟨hl,hT,hf⟩⟩
          · intro hp
            obtain ⟨w,hw⟩ := mem_iUnion.mp hp
            obtain ⟨hl,hw⟩ := mem_iUnion.mp hw
            exact ⟨w,hl,hw.1,hw.2⟩]
      exact isOpen_iUnion fun w => isOpen_iUnion fun _ => ((hT w).isOpen.prod (fits_clopen w).isOpen)

theorem tests_complete {X : Type*} (T : X → RootedTree) {x : X} {z : Baire}
    (h : Branch (T x) z) : ∀ n, oneHotIn z ∈ tests T x n := by
  intro n
  unfold tests
  by_cases h0 : n % 3 = 0
  · rw [ite_eq_left h0]
    exact hasMark_in _ _
  · rw [ite_eq_right h0]
    by_cases h1 : n % 3 = 1
    · rw [ite_eq_left h1]
      exact noConflict_in _ _ _ _
    · rw [ite_eq_right h1]
      exact ⟨finitePrefix z (n/3),by simp [finitePrefix],h _,fits_in _ _⟩

theorem tests_sound {X : Type*} (T : X → RootedTree) {x : X} {d : Bits}
    (h : ∀ n, d ∈ tests T x n) : Branch (T x) (oneHotOut d) := by
  have hM (i : ℕ) : HasMark i d := by
    have he := h (3*i)
    have hm : (3*i)%3 = 0 := by omega
    have hd : (3*i)/3 = i := by omega
    simpa only [tests,ite_eq_left hm,hd,mem_ofPred_eq] using he
  have hC (i k l : ℕ) : NoConflict i k l d := by
    let a := Nat.pair i (Nat.pair k l)
    have he := h (3*a+1)
    have h₀ : (3*a+1)%3 ≠ 0 := by omega
    have h₁ : (3*a+1)%3 = 1 := by omega
    have hDiv : (3*a+1)/3 = a := by omega
    simpa only [tests,ite_eq_right h₀,ite_eq_left h₁,hDiv,a,Nat.unpair_pair,mem_ofPred_eq] using he
  intro n
  have he := h (3*n+2)
  have h₀ : (3*n+2)%3 ≠ 0 := by omega
  have h₁ : (3*n+2)%3 ≠ 1 := by omega
  have hDiv : (3*n+2)/3 = n := by omega
  simp only [tests,ite_eq_right h₀,ite_eq_right h₁,hDiv,mem_ofPred_eq] at he
  obtain ⟨w,hw,hT,hFits⟩ := he
  have eq := fits_out hM hC hFits
  rw [hw] at eq
  rwa [eq]

#print axioms tests_complete
#print axioms tests_sound
#print axioms tests_open_joint
end InvariantsUniversality.OpenJoining1042.OneHot
namespace InvariantsUniversality.OpenJoining1042.OpenCodes
open Set Function TopologicalSpace
open scoped Classical Topology
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.Packing

structure ClopenBasis (X : Type*) [TopologicalSpace X] where
  basis : ℕ → Set X
  clopen : ∀ n, IsClopen (basis n)
  spans : IsTopologicalBasis (range basis)

def ClopenBasis.prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (A : ClopenBasis X) (B : ClopenBasis Y) : ClopenBasis (X × Y) where
  basis n := A.basis (Nat.unpair n).1 ×ˢ B.basis (Nat.unpair n).2
  clopen n := (A.clopen (Nat.unpair n).1).prod (B.clopen (Nat.unpair n).2)
  spans := by
    have he : range (fun n => A.basis (Nat.unpair n).1 ×ˢ B.basis (Nat.unpair n).2) =
        image2 (· ×ˢ ·) (range A.basis) (range B.basis) := by
      ext s
      constructor
      · rintro ⟨n,rfl⟩
        exact ⟨_,mem_range_self _,_,mem_range_self _,rfl⟩
      · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
        exact ⟨Nat.pair i j,by simp⟩
    exact he.symm ▸ (A.spans.prod B.spans)

def openOf {X : Type*} [TopologicalSpace X] (B : ClopenBasis X) (c : Bits) : Set X :=
  ⋃ k : ℕ, ⋃ _ : c k = true, B.basis (Nat.unpair k).2

theorem openOf_open {X : Type*} [TopologicalSpace X] (B : ClopenBasis X) (c : Bits) :
    IsOpen (openOf B c) := isOpen_iUnion fun k => isOpen_iUnion fun _ =>
      (B.clopen (Nat.unpair k).2).isOpen

theorem joint_openOf_open {X : Type*} [TopologicalSpace X] (B : ClopenBasis X) :
    IsOpen {p : Bits × X | p.2 ∈ openOf B p.1} := by
  rw [show {p : Bits × X | p.2 ∈ openOf B p.1} =
      ⋃ k, {c : Bits | c k = true} ×ˢ B.basis (Nat.unpair k).2 by ext p; simp [openOf]]
  exact isOpen_iUnion fun k => (((isClopen_discrete {true}).preimage
    (continuous_apply k : Continuous (fun c : Bits => c k))).isOpen.prod
      (B.clopen (Nat.unpair k).2).isOpen)

noncomputable def openSectionCode {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (A : ClopenBasis P) (B : ClopenBasis X) (W : Set (P × X)) (p : P) : Bits :=
  fun n => decide (p ∈ A.basis (Nat.unpair n).1 ∧ A.basis (Nat.unpair n).1 ×ˢ B.basis (Nat.unpair n).2 ⊆ W)

theorem openSectionCode_continuous {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (A : ClopenBasis P) (B : ClopenBasis X) (W : Set (P × X)) :
    Continuous (openSectionCode A B W) := by
  apply continuous_pi
  intro n
  let U := A.basis (Nat.unpair n).1
  let h : Prop := U ×ˢ B.basis (Nat.unpair n).2 ⊆ W
  have he : {p | openSectionCode A B W p n = true} = U ∩ {p : P | h} := by
    ext p; simp [openSectionCode,U,h]
  have hc : IsClopen {p | openSectionCode A B W p n = true} := by
    rw [he]
    exact (A.clopen _).inter (constant_clopen h)
  rw [continuous_def]
  intro s _
  have he' : (fun p => openSectionCode A B W p n) ⁻¹' s =
      (⋃ _ : true ∈ s, {p | openSectionCode A B W p n = true}) ∪
      (⋃ _ : false ∈ s, {p | openSectionCode A B W p n = true}ᶜ) := by
    ext p
    cases hv : openSectionCode A B W p n <;> simp [hv]
  rw [he']
  exact (isOpen_iUnion fun _ => hc.isOpen).union (isOpen_iUnion fun _ => hc.isClosed.isOpen_compl)

theorem openSectionCode_exact {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    (A : ClopenBasis P) (B : ClopenBasis X) {W : Set (P × X)} (hW : IsOpen W) (p : P) :
    openOf B (openSectionCode A B W p) = {x | (p,x) ∈ W} := by
  ext x
  constructor
  · intro hx
    obtain ⟨n,hon,hmem⟩ := by simpa only [openOf,mem_iUnion] using hx
    have ha : p ∈ A.basis (Nat.unpair n).1 ∧
        A.basis (Nat.unpair n).1 ×ˢ B.basis (Nat.unpair n).2 ⊆ W :=
      decide_eq_true_eq.mp hon
    exact ha.2 ⟨ha.1,hmem⟩
  · intro hx
    have hp : (p,x) ∈ W := hx
    obtain ⟨_,⟨U,⟨i,rfl⟩,V,⟨j,rfl⟩,rfl⟩,⟨hpa,hxb⟩,hsub⟩ :=
      (A.spans.prod B.spans).exists_subset_of_mem_open hp hW
    simpa only [openOf,mem_iUnion,Nat.unpair_pair] using
      (show ∃ n : ℕ, ∃ _ : openSectionCode A B W p n = true, x ∈ B.basis (Nat.unpair n).2 from
        ⟨Nat.pair i j,by simp [openSectionCode,hpa,hsub],by simpa only [Nat.unpair_pair] using hxb⟩)

noncomputable def baireBasis : ClopenBasis Baire where
  basis n := atom (some (addressAt n))
  clopen n := atom_clopen _
  spans := by
    have he : range (fun n => atom (some (addressAt n))) =
        {s : Set Baire | ∃ (x : Baire) (n : ℕ), s = PiNat.cylinder x n} := by
      ext s
      constructor
      · rintro ⟨n,rfl⟩
        change atom (some (addressAt n)) ∈ _
        rw [atom_eq_cylinder]
        exact ⟨_,_,rfl⟩
      · rintro ⟨x,n,rfl⟩
        refine ⟨Encodable.encode (finitePrefix x n),?_⟩
        simp only [addressAt_encode,atom_eq_cylinder]
        have hlen : (finitePrefix x n).length = n := by simp [finitePrefix]
        rw [hlen]
        apply PiNat.mem_cylinder_iff_eq.mp
        intro i hi
        have h' : i < (finitePrefix x n).length := hlen.symm ▸ hi
        change ((finitePrefix x n)[i]?).getD 0 = x i
        rw [List.getElem?_eq_getElem h',Option.getD_some]
        simp only [finitePrefix,List.getElem_ofFn]
    rw [he]
    exact PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)

#print axioms openSectionCode_exact
noncomputable def cantorBasis : ClopenBasis Bits where
  basis n := InvariantsUniversality.OpenJoining1042.SupportedPick.cyl
    (InvariantsUniversality.OpenJoining1042.SupportedPick.wordAt n)
  clopen n := InvariantsUniversality.OpenJoining1042.SupportedPick.cyl_clopen _
  spans := by
    open InvariantsUniversality.OpenJoining1042.SupportedPick in
    have he : range (fun n => cyl (wordAt n)) =
        {s : Set Bits | ∃ (x : Bits) (n : ℕ), s = PiNat.cylinder x n} := by
      ext s
      constructor
      · rintro ⟨n,rfl⟩
        exact ⟨_,_,rfl⟩
      · rintro ⟨x,n,rfl⟩
        refine ⟨Encodable.encode (trunc x n),?_⟩
        change cyl (wordAt (Encodable.encode (trunc x n))) = PiNat.cylinder x n
        rw [wordAt_encode,trunc_cyl]
    rw [he]
    exact PiNat.isTopologicalBasis_cylinders (fun _ => Bool)

noncomputable def pairBasis : ClopenBasis (Bits × Bits) := cantorBasis.prod cantorBasis
noncomputable def fieldBasis : ClopenBasis (Baire × (Bits × Bits)) := baireBasis.prod pairBasis

end InvariantsUniversality.OpenJoining1042.OpenCodes
namespace InvariantsUniversality.OpenJoining1042.Transport
open Set Function MeasureTheory TopologicalSpace
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.Packing
open InvariantsUniversality.OpenJoining1042.OneHot
open InvariantsUniversality.OpenJoining1042.Couplings
open InvariantsUniversality.OpenJoining1042.DyadicPortal
open InvariantsUniversality.OpenJoining1042.ArbitraryOpen

def openForTree {X : Type*} (T : X → RootedTree) : Set (X × (Cantor × Cantor)) :=
  {p | ∃ n, p.2.1 ∈ firstOne n ∧ (shear p.2).2 ∈ tests T p.1 n}

theorem openForTree_open {X : Type*} [TopologicalSpace X] (T : X → RootedTree)
    (hT : ∀ w, IsClopen {x | w ∈ (T x).carrier}) : IsOpen (openForTree T) := by
  rw [show openForTree T =
      ⋃ n, {p : X × (Cantor × Cantor) | p.2.1 ∈ firstOne n} ∩
        {p | (p.1,(shear p.2).2) ∈ {q : X × Bits | q.2 ∈ tests T q.1 n}} by
    ext p; simp [openForTree]]
  exact isOpen_iUnion fun n => ((firstOne_clopen n).isOpen.preimage
    (continuous_fst.comp continuous_snd)).inter ((tests_open_joint T hT n).preimage
      (continuous_fst.prodMk (continuous_snd.comp (shear_continuous.comp continuous_snd))))

theorem portal_at {X : Type*} (T : X → RootedTree) (x : X) :
    {r : Cantor × Cantor | (x,r) ∈ openForTree T} = Portal (tests T x) := by
  ext r
  simp [Portal,openForTree,shear]

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

theorem dirac_mass_one_iff (d : Cantor) (E : Set Cantor) (hE : MeasurableSet E) :
    Measure.dirac d E = 1 ↔ d ∈ E := by
  rw [Measure.dirac_apply' d hE]
  by_cases hd : d ∈ E <;> simp [hd]

theorem tree_good_measurable (T : X → RootedTree)
    (hT : ∀ w, IsClopen {x | w ∈ (T x).carrier}) (x : X) :
    MeasurableSet {d : Cantor | good (openForTree T) x d} := by
  let f : Cantor → X × Cantor := fun d => (x,d)
  have hf : Measurable f := measurable_const.prodMk measurable_id
  exact hf (good_borel _ (openForTree_open T hT))

omit [MeasurableSpace X] [BorelSpace X] in
theorem tree_mass_via_tests (T : X → RootedTree)
    (hT : ∀ w, IsClopen {x | w ∈ (T x).carrier}) (x : X) (χ : Measure Cantor)
    [IsProbabilityMeasure χ] :
    Glue χ {r | (x,r) ∈ openForTree T} = 1 ↔ χ (⋂ n, tests T x n) = 1 := by
  have hU (n : ℕ) : MeasurableSet (tests T x n) := by
    let f : Bits → X × Bits := fun d => (x,d)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    exact ((tests_open_joint T hT n).preimage hf).measurableSet
  rw [portal_at]
  exact portal_full χ (tests T x) hU

theorem tests_good (T : X → RootedTree) (hT : ∀ w, IsClopen {x | w ∈ (T x).carrier})
    (x : X) (d : Cantor) :
    good (openForTree T) x d ↔ ∀ n, d ∈ tests T x n := by
  let χ : Measure Cantor := Measure.dirac d
  have hO : IsOpen (openForTree T) := openForTree_open T hT
  have hE (n : ℕ) : MeasurableSet (tests T x n) := by
    let f : Bits → X × Bits := fun e => (x,e)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    exact ((tests_open_joint T hT n).preimage hf).measurableSet
  have hA : (∀ᵐ e ∂χ, good (openForTree T) x e) ↔ good (openForTree T) x d :=
    ae_dirac_iff (tree_good_measurable T hT x)
  exact hA.symm.trans ((full_event_iff_good_ae (openForTree T) hO χ x).symm.trans
    ((tree_mass_via_tests T hT x χ).trans
      ((dirac_mass_one_iff d (⋂ n, tests T x n) (MeasurableSet.iInter hE)).trans mem_iInter)))


theorem tree_feasible_iff (T : X → RootedTree) (hT : ∀ w, IsClopen {x | w ∈ (T x).carrier})
    (x : X) :
    (∃ π : Measure (Cantor × Cantor), CouplingLaw π ∧
      π {r | (x,r) ∈ openForTree T} = 1) ↔ ∃ z : Baire, Branch (T x) z := by
  rw [law_exists_iff_point_exists _ (openForTree_open T hT)]
  exact ⟨fun ⟨d,hd⟩ => ⟨oneHotOut d,tests_sound T ((tests_good T hT x d).mp hd)⟩,
    fun ⟨z,hz⟩ => ⟨oneHotIn z,(tests_good T hT x _).mpr (tests_complete T hz)⟩⟩

theorem tree_field_iff (T : X → RootedTree) (hT : ∀ w, IsClopen {x | w ∈ (T x).carrier}) :
    (∃ π : X → Measure (Cantor × Cantor), Measurable π ∧
      ∀ x, CouplingLaw (π x) ∧ π x {r | (x,r) ∈ openForTree T} = 1) ↔
      ∃ z : X → Baire, Measurable z ∧ ∀ x, Branch (T x) (z x) := by
  rw [law_field_iff_point_field _ (openForTree_open T hT)]
  exact ⟨fun ⟨d,hd,h⟩ => ⟨oneHotOut ∘ d,oneHotOut_measurable.comp hd,
      fun x => tests_sound T ((tests_good T hT x _).mp (h x))⟩,
    fun ⟨z,hz,h⟩ => ⟨oneHotIn ∘ z,oneHotIn_continuous.measurable.comp hz,
      fun x => (tests_good T hT x _).mpr (tests_complete T (h x))⟩⟩

end

#print axioms tree_feasible_iff
#print axioms tree_field_iff
end InvariantsUniversality.OpenJoining1042.Transport
namespace InvariantsUniversality.OpenJoining1042.WeakLaw
open Set Function MeasureTheory TopologicalSpace
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.OpenCodes
open InvariantsUniversality.OpenJoining1042.Couplings
open InvariantsUniversality.OpenJoining1042.ArbitraryOpen

theorem clopen_generate {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (B : ClopenBasis Y) :
    (inferInstance : MeasurableSpace Y) = MeasurableSpace.generateFrom {E : Set Y | IsClopen E} := by
  refine le_antisymm ?_ ?_
  · rw [show (inferInstance : MeasurableSpace Y) = borel Y from BorelSpace.measurable_eq,
      B.spans.borel_eq_generateFrom]
    exact MeasurableSpace.generateFrom_mono (fun _ ⟨n,hn⟩ => hn ▸ B.clopen n)
  · exact MeasurableSpace.generateFrom_le (fun _ h => h.isOpen.measurableSet)

theorem weakEval_continuous {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y] {S : Set Y} (hS : IsClopen S) :
    Continuous (fun μ : ProbabilityMeasure Y => (μ : Measure Y) S) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  exact ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    continuousAt_id (by simp [hS])

theorem rawMeasure_of_weakBorel {X : Type*} [MeasurableSpace X]
    {f : X → ProbabilityMeasure (Cantor × Cantor)}
    (hf : @Measurable X _ _ (borel _) f) : Measurable (fun x => (f x : Measure (Cantor × Cantor))) := by
  let _ : MeasurableSpace (ProbabilityMeasure (Cantor × Cantor)) := borel _
  have : BorelSpace (ProbabilityMeasure (Cantor × Cantor)) := ⟨rfl⟩
  let _ : ∀ x : X, IsProbabilityMeasure (f x : Measure (Cantor × Cantor)) := fun x => (f x).2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (clopen_generate pairBasis) (fun _ hA _ hB _ => hA.inter hB) ?_
  intro s hs
  exact (weakEval_continuous hs).measurable.comp hf

noncomputable def diracC (d : Cantor) : ProbabilityMeasure Cantor :=
  ⟨Measure.dirac d, Measure.dirac.isProbabilityMeasure⟩

theorem diracC_continuous : Continuous diracC := by
  refine ProbabilityMeasure.continuous_iff_forall_continuous_lintegral.mpr (fun f => ?_)
  have hf : Measurable (fun x : Cantor => (f x : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal_iff.mpr f.continuous.measurable
  simp only [diracC,ProbabilityMeasure.coe_mk,lintegral_dirac' _ hf]
  exact ENNReal.continuous_coe.comp f.continuous

noncomputable def diracGlue (d : Cantor) : ProbabilityMeasure (Cantor × Cantor) :=
  ⟨Glue (Measure.dirac d),inferInstance⟩

theorem diracGlue_continuous : Continuous diracGlue := by
  let h : ProbabilityMeasure Cantor := ⟨fairHaar,inferInstance⟩
  have he : diracGlue = fun d =>
      ProbabilityMeasure.map (h.prod (diracC d)) shear := by
    funext d
    apply Subtype.ext
    rfl
  rw [he]
  exact (ProbabilityMeasure.continuous_map shear_continuous).comp
    (ProbabilityMeasure.continuous_prod.comp
      (continuous_const.prodMk diracC_continuous))

theorem diracGlue_borel {X : Type*} [MeasurableSpace X] (d : X → Cantor)
    (hd : Measurable d) : @Measurable X _ _ (borel _) (diracGlue ∘ d) := by
  let _ : MeasurableSpace (ProbabilityMeasure (Cantor × Cantor)) := borel _
  have : BorelSpace (ProbabilityMeasure (Cantor × Cantor)) := ⟨rfl⟩
  exact diracGlue_continuous.measurable.comp hd

def F : Set (ProbabilityMeasure (Cantor × Cantor)) := {π | CouplingLaw (π : Measure _)}

theorem F_closed : IsClosed F := by
  let h : ProbabilityMeasure Cantor := ⟨fairHaar,inferInstance⟩
  have he : F =
      {π | ProbabilityMeasure.map π Prod.fst = h} ∩ {π | ProbabilityMeasure.map π Prod.snd = h} ∩
        ⋂ s : Cantor, {π | ProbabilityMeasure.map π (translate s) = π} := by
    ext π
    simp only [F,mem_ofPred_eq,mem_inter_iff,mem_iInter,CouplingLaw,Couplings.Symmetric]
    constructor
    · rintro ⟨h1,h2,h3⟩
      exact ⟨⟨Subtype.ext h1,Subtype.ext h2⟩,fun s => Subtype.ext (h3 s)⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨congrArg Subtype.val h1,congrArg Subtype.val h2,fun s => congrArg Subtype.val (h3 s)⟩
  rw [he]
  exact ((isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)).inter
      (isClosed_iInter fun s => isClosed_eq (ProbabilityMeasure.continuous_map
        (translate_continuous s)) continuous_id)

theorem F_compact : IsCompact F := F_closed.isCompact

theorem F_contains_actual_mixtures (a b : ℝ≥0∞) (hab : a+b=1)
    {π ρ : Measure (Cantor × Cantor)} (hπ : CouplingLaw π) (hρ : CouplingLaw ρ) :
    CouplingLaw (a • π + b • ρ) := by
  have law (f : (Cantor × Cantor) → Cantor) (hf : Measurable f)
      (hπ : π.map f = fairHaar) (hρ : ρ.map f = fairHaar) :
      (a • π + b • ρ).map f = fairHaar := by
    rw [Measure.map_add _ _ hf,Measure.map_smul,Measure.map_smul,hπ,hρ,← add_smul,hab,one_smul] <;>
      exact hf.aemeasurable
  refine ⟨law Prod.fst measurable_fst hπ.1 hρ.1,law Prod.snd measurable_snd hπ.2.1 hρ.2.1,?_⟩
  intro s
  rw [Measure.map_add _ _ (translate_continuous s).measurable,
    Measure.map_smul,Measure.map_smul,hπ.2.2 s,hρ.2.2 s] <;>
      exact (translate_continuous s).measurable.aemeasurable

section
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

def WeakFeasible (P : Set (X × (Cantor × Cantor))) (x : X) : Prop :=
  ∃ π : ProbabilityMeasure (Cantor × Cantor), π ∈ F ∧ (π : Measure _) {p | (x,p) ∈ P} = 1

def WeakSelects (P : Set (X × (Cantor × Cantor))) : Prop :=
  ∃ π : X → ProbabilityMeasure (Cantor × Cantor), @Measurable X _ _ (borel _) π ∧
    ∀ x, π x ∈ F ∧ (π x : Measure _) {p | (x,p) ∈ P} = 1

omit [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem weakFeasible_iff_actual {P : Set (X × (Cantor × Cantor))} (x : X) :
    WeakFeasible P x ↔ ∃ π : Measure (Cantor × Cantor),
      CouplingLaw π ∧ π {p | (x,p) ∈ P} = 1 := by
  constructor
  · rintro ⟨π,h,hm⟩
    exact ⟨π,h,hm⟩
  · rintro ⟨π,h,hm⟩
    have hP : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ,h.1,measure_univ]⟩
    exact ⟨⟨π,hP⟩,h,hm⟩

theorem weakSelects_iff_good {P : Set (X × (Cantor × Cantor))} (hP : IsOpen P) :
    WeakSelects P ↔ ∃ y : X → Cantor, Measurable y ∧ ∀ x, good P x (y x) := by
  constructor
  · rintro ⟨π,hπ,hm⟩
    exact (law_field_iff_point_field P hP).mp
      ⟨fun x => π x, rawMeasure_of_weakBorel hπ,hm⟩
  · rintro ⟨y,hy,hm⟩
    refine ⟨diracGlue ∘ y,diracGlue_borel y hy,fun x => ?_⟩
    change CouplingLaw (Glue (Measure.dirac (y x))) ∧
      Glue (Measure.dirac (y x)) {p | (x,p) ∈ P} = 1
    exact ⟨glue_isCoupling _, (full_event_iff_good_ae P hP _ _).mpr
      ((ae_dirac_iff ((good_borel P hP).preimage (measurable_const.prodMk measurable_id))).mpr (hm x))⟩

end

#print axioms F_compact
#print axioms F_contains_actual_mixtures
#print axioms weakSelects_iff_good
end InvariantsUniversality.OpenJoining1042.WeakLaw

namespace InvariantsUniversality.OpenJoining1042.Printed
open Set Function MeasureTheory TopologicalSpace
open scoped Classical ENNReal Topology
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.OpenJoining1042.GuardedTrees
open InvariantsUniversality.OpenJoining1042.RawGuard
open InvariantsUniversality.OpenJoining1042.ClosedTrees
open InvariantsUniversality.OpenJoining1042.Packing
open InvariantsUniversality.OpenJoining1042.FBU
open InvariantsUniversality.OpenJoining1042.Projective
open InvariantsUniversality.OpenJoining1042.UpperCode
open InvariantsUniversality.OpenJoining1042.OpenCodes
open InvariantsUniversality.OpenJoining1042.ArbitraryOpen
open InvariantsUniversality.OpenJoining1042.Transport
open InvariantsUniversality.OpenJoining1042.OneHot
open InvariantsUniversality.OpenJoining1042.WeakLaw

def Solo (c : Bits) : Prop :=
  ∃ π : ProbabilityMeasure (Cantor × Cantor), π ∈ F ∧ (π : Measure _) (openOf pairBasis c) = 1

def Field (c : Bits) : Prop := WeakSelects (openOf fieldBasis c)

def PointwiseFeasible (c : Bits) : Prop := ∀ x : Baire, WeakFeasible (openOf fieldBasis c) x

def SoloUniversal : Set ((Bits × Unit) × (Cantor × Cantor)) :=
  {p | p.2 ∈ openOf pairBasis p.1.1}

def FieldUniversal : Set ((Bits × Baire) × (Cantor × Cantor)) :=
  {p | (p.1.2,p.2) ∈ openOf fieldBasis p.1.1}

theorem soloUniversal_open : IsOpen SoloUniversal :=
  (joint_openOf_open pairBasis).preimage ((continuous_fst.comp continuous_fst).prodMk continuous_snd)

theorem fieldUniversal_open : IsOpen FieldUniversal :=
  (joint_openOf_open fieldBasis).preimage ((continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

def soloUpperInput (p : Bits × Cantor) : (Bits × Unit) × Cantor := ((p.1,()),p.2)

theorem soloUpperInput_measurable : Measurable soloUpperInput := by
  have h₁ : Measurable (fun p : Bits × Cantor => (p.1,())) :=
    measurable_fst.prodMk measurable_const
  have h₂ : Measurable (fun p : Bits × Cantor => p.2) := measurable_snd
  exact h₁.prodMk h₂

def SoloGood : Set ((Bits × Unit) × Cantor) :=
  {p | good SoloUniversal p.1 p.2}

theorem soloGood_measurable : MeasurableSet SoloGood :=
  good_borel SoloUniversal soloUniversal_open

theorem solo_analytic : AnalyticSet {c | Solo c} := by
  let R : Set (Bits × Cantor) := soloUpperInput ⁻¹' SoloGood
  have hR : MeasurableSet R := soloUpperInput_measurable soloGood_measurable
  have he : {c | Solo c} = Prod.fst '' R := by
    ext c
    change WeakFeasible SoloUniversal (c,()) ↔ c ∈ Prod.fst '' R
    rw [weakFeasible_iff_actual,law_exists_iff_point_exists _ soloUniversal_open]
    constructor
    · rintro ⟨d,hd⟩
      exact ⟨(c,d),hd,rfl⟩
    · rintro ⟨⟨c',d⟩,hd,h⟩
      change c' = c at h
      subst c'
      exact ⟨d,hd⟩
  let pack (z : Baire) : Bits × Cantor := (decodeY z,fun i => unflag (lane z 1 i))
  have hc : Continuous pack := decodeY_continuous.prodMk (readFlags_continuous.comp (lane_continuous 1))
  have hm : Measurable pack := decodeY_continuous.measurable.prodMk
    (readFlags_continuous.measurable.comp (lane_continuous 1).measurable)
  have hSurj : Surjective pack := by
    rintro ⟨b,d⟩
    refine ⟨pairTapes (fun i => flag (b i)) (fun i => flag (d i)),?_⟩
    apply Prod.ext
    · funext i
      simp [pack,decodeY]
    · funext i
      simp [pack]
  have hImage : Prod.fst '' R = (Prod.fst ∘ pack) '' (pack ⁻¹' R) := by
    ext q
    constructor
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨p,rfl⟩ := hSurj z
      exact ⟨p,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨pack z,hz,rfl⟩
  have hPolish : PolishSpace Baire := by constructor
  rw [he,hImage]
  exact (hm hR).analyticSet.image_of_continuous (continuous_fst.comp hc)

def fieldUpperInput (p : Bits × (Baire × Cantor)) : (Bits × Baire) × Cantor :=
  ((p.1,p.2.1),p.2.2)

theorem fieldUpperInput_measurable : Measurable fieldUpperInput := by
  have h₀ : Measurable (fun p : Bits × (Baire × Cantor) => p.1) := measurable_fst
  have h₁ : Measurable (fun p : Bits × (Baire × Cantor) => p.2.1) :=
    measurable_fst.comp measurable_snd
  have h₂ : Measurable (fun p : Bits × (Baire × Cantor) => p.2.2) :=
    measurable_snd.comp measurable_snd
  exact (h₀.prodMk h₁).prodMk h₂

def FieldGood : Set ((Bits × Baire) × Cantor) :=
  {p | good FieldUniversal p.1 p.2}

theorem fieldGood_measurable : MeasurableSet FieldGood :=
  good_borel FieldUniversal fieldUniversal_open

theorem field_SigmaTwo : SigmaTwo {c | Field c} := by
  let R : Set (Bits × (Baire × Cantor)) := fieldUpperInput ⁻¹' FieldGood
  have hR : MeasurableSet R := fieldUpperInput_measurable fieldGood_measurable
  have he : {c | Field c} = {c | ∃ f : Baire → Cantor, Measurable f ∧ ∀ x, (c,x,f x) ∈ R} := by
    ext c
    exact weakSelects_iff_good (openOf_open fieldBasis c)
  rw [he]
  exact raw_map_forall_upper R hR

theorem solo_hard {A : Set Baire} (hA : AnalyticSet A) :
    ∃ e : Baire → Bits, Continuous e ∧ ∀ u, u ∈ A ↔ Solo (e u) := by
  have hPolish : PolishSpace Baire := by constructor
  have hExpanded : AnalyticSet (Prod.fst ⁻¹' A : Set (Baire × Baire)) :=
    hA.preimage continuous_fst
  obtain ⟨H,hH,hEq⟩ := analytic_pair_closed_source _ hExpanded
  let T (u : Baire) := InputTree H u (fun _ => 0)
  have hT (w : Address) : IsClopen {u | w ∈ (T u).carrier} :=
    (inputTree_member_clopen H w).preimage (continuous_id.prodMk continuous_const)
  let P := openForTree T
  have hP : IsOpen P := openForTree_open T hT
  let e := openSectionCode baireBasis pairBasis P
  refine ⟨e,openSectionCode_continuous _ _ _,fun u => ?_⟩
  have hCode : openOf pairBasis (e u) = {p | (u,p) ∈ P} :=
    openSectionCode_exact _ _ hP u
  change u ∈ A ↔ Solo (e u)
  change u ∈ A ↔ ∃ π : ProbabilityMeasure _, π ∈ F ∧ (π : Measure _) (openOf pairBasis (e u)) = 1
  rw [hCode]
  change u ∈ A ↔ WeakFeasible P u
  rw [weakFeasible_iff_actual,tree_feasible_iff T hT u]
  refine (hEq u (fun _ => 0)).trans ?_
  exact exists_congr fun z => (section_branch_iff hH _ _).symm

theorem field_hard_everywhere {A : Set Baire} (hA : SigmaTwo A) :
    ∃ e : Baire → Bits, Continuous e ∧ (∀ u, PointwiseFeasible (e u)) ∧
      ∀ u, u ∈ A ↔ Field (e u) := by
  obtain ⟨R,hR,hTotal,hA⟩ := arbitrary_SigmaTwo_closed_total_uniformizer hA
  let H : Set (Baire × Baire) := {p | (lane p.1 0,lane p.1 1,p.2) ∈ R}
  have hH : IsClosed H := hR.preimage (((lane_continuous 0).comp continuous_fst).prodMk
    (((lane_continuous 1).comp continuous_fst).prodMk continuous_snd))
  let T (p : Baire × Baire) := InputTree H p.1 p.2
  have hT (w : Address) : IsClopen {p | w ∈ (T p).carrier} := inputTree_member_clopen H w
  have hBranch (u x z : Baire) : Branch (T (u,x)) z ↔ (u,x,z) ∈ R := by
    rw [show T (u,x) = sectionTree H (pairTapes u x) from rfl, section_branch_iff hH]
    simp [H]
  let P0 := openForTree T
  have hP0 : IsOpen P0 := openForTree_open T hT
  let P : Set (Baire × (Baire × (Cantor × Cantor))) := {p | ((p.1,p.2.1),p.2.2) ∈ P0}
  have hP : IsOpen P := hP0.preimage
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd))
  let e := openSectionCode baireBasis fieldBasis P
  refine ⟨e,openSectionCode_continuous _ _ _,?_,?_⟩
  · intro u
    have hc : openOf fieldBasis (e u) = {p | (u,p) ∈ P} := openSectionCode_exact _ _ hP _
    intro x
    have hSec : {p : Cantor × Cantor | (x,p) ∈ openOf fieldBasis (e u)} =
        {p | ((u,x),p) ∈ P0} := by
      ext p
      simp only [mem_ofPred_eq,hc,P]
    rw [weakFeasible_iff_actual,hSec,tree_feasible_iff T hT (u,x)]
    obtain ⟨z,hz⟩ := hTotal u x
    exact ⟨z,(hBranch u x z).mpr hz⟩
  · intro u
    let Tu (x : Baire) := T (u,x)
    have hTu (w : Address) : IsClopen {x | w ∈ (Tu x).carrier} :=
      (hT w).preimage (continuous_const.prodMk continuous_id)
    have hc : openOf fieldBasis (e u) = openForTree Tu := openSectionCode_exact _ _ hP _
    rw [Field,hc,weakSelects_iff_good (openForTree_open Tu hTu)]
    refine (hA u).trans ?_
    constructor
    · rintro ⟨f,hf,hr⟩
      exact ⟨oneHotIn ∘ f,oneHotIn_continuous.measurable.comp hf,fun x =>
        (tests_good Tu hTu x _).mpr (tests_complete Tu ((hBranch u x (f x)).mpr (hr x)))⟩
    · rintro ⟨f,hf,hr⟩
      exact ⟨oneHotOut ∘ f,oneHotOut_measurable.comp hf,fun x =>
        (hBranch u x _).mp (tests_sound Tu ((tests_good Tu hTu x _).mp (hr x)))⟩

structure PrintedOpenJoining1042 : Prop where
  invariant_family_compact : IsCompact F
  invariant_family_convex :
    ∀ (a b : ℝ≥0∞), a+b=1 → ∀ π ρ : Measure (Cantor × Cantor),
      Couplings.CouplingLaw π → Couplings.CouplingLaw ρ → Couplings.CouplingLaw (a • π + b • ρ)
  one_open_analytic : AnalyticSet {c | Solo c}
  one_open_hard : ∀ A : Set Baire, AnalyticSet A →
    ∃ e : Baire → Bits, Continuous e ∧ ∀ u, u ∈ A ↔ Solo (e u)
  all_parameter_SigmaTwo : SigmaTwo {c | Field c}
  all_parameter_hard_pointwise : ∀ A : Set Baire, SigmaTwo A →
    ∃ e : Baire → Bits, Continuous e ∧ (∀ u, PointwiseFeasible (e u)) ∧
      ∀ u, u ∈ A ↔ Field (e u)

theorem printed_open_events_with_fixed_translation_symmetry_10_4_2 : PrintedOpenJoining1042 :=
  ⟨F_compact,fun a b hab _ _ => F_contains_actual_mixtures a b hab,solo_analytic,
    fun _ hA => solo_hard hA,field_SigmaTwo,fun _ hA => field_hard_everywhere hA⟩

#print axioms printed_open_events_with_fixed_translation_symmetry_10_4_2
end InvariantsUniversality.OpenJoining1042.Printed
