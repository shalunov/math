module
public import JointGroupsSortedRoutesExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def typedRouteArgs {P : SortedOperationSignature.{u}} {X : P.sorts → Type u}
    (d : ∀ t, X t) (f : P.Sym) (i : Fin (P.arity f)) (x : X (P.input f i)) :
    ∀ j, X (P.input f j) :=
  fun j => if h : i = j then h ▸ x else d (P.input f j)

theorem typedRouteArgs_at {P : SortedOperationSignature.{u}} {X : P.sorts → Type u}
    (d : ∀ t, X t) (f : P.Sym) (i : Fin (P.arity f)) (x : X (P.input f i)) :
    typedRouteArgs d f i x i = x := by simp [typedRouteArgs]

theorem typedRouteArgs_map {P : SortedOperationSignature.{u}} {X Y : P.sorts → Type u}
    (d : ∀ t, X t) (e : ∀ t, X t → Y t) (f : P.Sym) (i : Fin (P.arity f)) (x : X (P.input f i)) :
    typedRouteArgs (fun t => e t (d t)) f i (e (P.input f i) x) =
      (fun j => e (P.input f j) (typedRouteArgs d f i x j)) := by
  funext j
  by_cases h : i = j
  · subst j
    simp only [typedRouteArgs_at]
  · simp only [typedRouteArgs,dite_eq_right h]

section Eval
variable {P : SortedOperationSignature.{u}} {X : P.sorts → Type u}
variable (op : ∀ f : P.Sym, (∀ i, X (P.input f i)) → X (P.output f)) (d : ∀ t, X t)
variable (s : P.sorts) (x : X s)

def evaluateSortRoute : (n : ℕ) → (t : P.sorts) → X t
  | 0,t => if h : s = t then h ▸ x else d t
  | n+1,t => if h : s = t then h ▸ x else
      match treeIncoming s t with
      | none => d t
      | some a => a.2.property ▸ op a.1 (typedRouteArgs d a.1 a.2.val
          (evaluateSortRoute n (P.input a.1 a.2.val)))

theorem evaluateSortRoute_root (n : ℕ) : evaluateSortRoute op d s x n s = x := by
  cases n <;> simp [evaluateSortRoute]

theorem evaluateSortRoute_step (n : ℕ) (f : P.Sym) (i : Fin (P.arity f)) (hne : s ≠ P.output f)
    (h : treeIncoming s (P.output f) = some ⟨f,⟨i,rfl⟩⟩) :
    evaluateSortRoute op d s x (n+1) (P.output f) =
      op f (typedRouteArgs d f i (evaluateSortRoute op d s x n (P.input f i))) := by
  simp only [evaluateSortRoute,dite_eq_right hne,h]

variable {Y : P.sorts → Type u}
variable (op' : ∀ f : P.Sym, (∀ i, Y (P.input f i)) → Y (P.output f)) (e : ∀ t, X t → Y t)
variable (he : ∀ f v, op' f (fun i => e (P.input f i) (v i)) = e (P.output f) (op f v))

include he in
theorem evaluateSortRoute_maps (n : ℕ) (t : P.sorts) :
    evaluateSortRoute op' (fun t => e t (d t)) s (e s x) n t =
      e t (evaluateSortRoute op d s x n t) := by
  induction n generalizing t with
  | zero =>
    by_cases hs : s = t
    · subst t
      simp only [evaluateSortRoute_root]
    · simp only [evaluateSortRoute,dite_eq_right hs]
  | succ n ih =>
    by_cases hs : s = t
    · subst t
      simp only [evaluateSortRoute_root]
    · cases h : treeIncoming s t with
      | none => simp only [evaluateSortRoute,dite_eq_right hs,h]
      | some a =>
        obtain ⟨f,i,ht⟩ := a
        subst t
        simp only [evaluateSortRoute_step _ _ _ _ _ _ _ hs h,ih,typedRouteArgs_map,he]
end Eval

def routeDummySorts {P : SortedOperationSignature.{u}} (s : P.sorts) : ℕ → P.sorts → Finset P.sorts
  | 0,t => {t}
  | n+1,t =>
    match treeIncoming s t with
    | none => {t}
    | some a => insert t ((Finset.univ.image (P.input a.1)) ∪ routeDummySorts s n (P.input a.1 a.2.val))

section Support
variable {P : SortedOperationSignature.{u}} {X : P.sorts → Type u}
variable (op : ∀ f : P.Sym, (∀ i, X (P.input f i)) → X (P.output f)) (d d' : ∀ t, X t)
variable (s : P.sorts) (x : X s)

theorem evaluateSortRoute_uses (n : ℕ) (t : P.sorts)
    (h : ∀ z ∈ routeDummySorts s n t, d z = d' z) :
    evaluateSortRoute op d s x n t = evaluateSortRoute op d' s x n t := by
  induction n generalizing t with
  | zero =>
    by_cases hs : s = t
    · subst t
      simp only [evaluateSortRoute_root]
    · simp only [evaluateSortRoute,dite_eq_right hs]
      exact h t (Finset.mem_singleton_self _)
  | succ n ih =>
    by_cases hs : s = t
    · subst t
      simp only [evaluateSortRoute_root]
    · cases he : treeIncoming s t with
      | none =>
        simp only [evaluateSortRoute,dite_eq_right hs,he]
        apply h
        simp only [routeDummySorts,he,Finset.mem_singleton]
      | some a =>
        obtain ⟨f,i,ht⟩ := a
        subst t
        simp only [evaluateSortRoute_step _ _ _ _ _ _ _ hs he]
        rw [ih _ (fun z hz => h z (by
          simp only [routeDummySorts,he]
          exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hz)))]
        congr 1
        funext j
        by_cases hj : i = j
        · simp only [typedRouteArgs,dite_eq_left hj]
        · simp only [typedRouteArgs,dite_eq_right hj]
          apply h
          simp only [routeDummySorts,he]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
end Support

#print axioms evaluateSortRoute_maps
#print axioms evaluateSortRoute_uses
end
end IU.Root.Ch17.JointGroups
