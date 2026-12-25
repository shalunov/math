import IUGregoryActualGuardedRootedTreesAndBranches
import IUGregoryActualGuardedTreeFirstNat
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Set.Countable

namespace InvariantsUniversality.OpenJoining1042.GuardedTrees
open Set
open scoped Classical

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

end InvariantsUniversality.OpenJoining1042.GuardedTrees
