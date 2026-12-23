module
public import JointGroupsSortedRouteTermsExact
public import JointGroupsSortedSeedCapacityExact

@[expose] public section
open scoped Cardinal Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section BinaryCopy
variable {P : SortedOperationSignature.{u}} {a : Cardinal.{u}} (B : BinarySetCode a)
variable (f : P.Sym) (i j : Fin (P.arity f))

def returnGuestRawOp (g : P.Sym) (v : Fin (P.arity g) → Option B.carrier) : Option B.carrier :=
  if h : f = g then
    (v (h ▸ i)).bind (fun x => (v (h ▸ j)).map (B.mul x))
  else if h : ∃ k, treeIncoming (P.output f) (P.output g) = some ⟨g,⟨k,rfl⟩⟩ then v h.choose
  else none

theorem returnGuestRawOp_at (v : Fin (P.arity f) → Option B.carrier) :
    returnGuestRawOp B f i j f v = (v i).bind (fun x => (v j).map (B.mul x)) := by
  simp [returnGuestRawOp]

theorem returnGuestRawOp_forward (g : P.Sym) (k : Fin (P.arity g))
    (h : treeIncoming (P.output f) (P.output g) = some ⟨g,⟨k,rfl⟩⟩)
    (v : Fin (P.arity g) → Option B.carrier) :
    returnGuestRawOp B f i j g v = v k := by
  have hne : f ≠ g := by
    intro hfg
    subst g
    rw [treeIncoming_root] at h
    cases h
  have hP : ∃ l, treeIncoming (P.output f) (P.output g) = some ⟨g,⟨l,rfl⟩⟩ := ⟨k,h⟩
  have hh := Option.some.inj (hP.choose_spec.symm.trans h)
  have hk : hP.choose = k := Fin.ext (congrArg (fun e : IncomingSortEnd P (P.output g) => (e.2.val : ℕ)) hh) 
  simp only [returnGuestRawOp,dite_eq_right hne,dite_eq_left hP,hk]

theorem returnGuestRoute_some (n : ℕ) (t : P.sorts)
    (hr : SortedReach P (P.output f) t) (hn : sortHeight (P.output f) t ≤ n) (x : B.carrier) :
    evaluateSortRoute (X:=fun _ => Option B.carrier) (returnGuestRawOp B f i j)
      (fun _ => none) (P.output f) (some x) n t = some x := by
  induction n generalizing t with
  | zero =>
    have ht := sortHeight_zero (P.output f) hr (Nat.eq_zero_of_le_zero hn)
    subst t
    exact evaluateSortRoute_root _ _ _ _ _
  | succ n ih =>
    by_cases hs : t = P.output f
    · subst t
      exact evaluateSortRoute_root _ _ _ _ _
    · obtain ⟨⟨g,k,ht⟩,he,hs',hsmall⟩ := treeIncoming_real (P.output f) hr hs
      subst t
      rw [evaluateSortRoute_step _ _ _ _ _ _ _ (Ne.symm hs) he,returnGuestRawOp_forward _ _ _ _ _ _ he,
        typedRouteArgs_at]
      exact ih _ hs' (Nat.lt_succ_iff.mp (hsmall.trans_le hn))

theorem returnGuestCarrier_card (ha : ℵ₀ ≤ a) : Cardinal.mk (Option B.carrier) ≤ a := by
  rw [Cardinal.mk_option]
  exact (add_le_add ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType a))
    (Cardinal.one_le_aleph0.trans ha)).trans_eq (Cardinal.add_eq_self ha)

def returnSortedGuest (ha : ℵ₀ ≤ a) : SortedSetCode P a :=
  normalizedSortedSet (fun _ => Option B.carrier) (fun _ => ⟨none⟩) (fun _ => returnGuestCarrier_card B ha)
    (returnGuestRawOp B f i j)

theorem returnSortedGuest_reads {b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (H : SortedSetCode P b)
    (hr : SortedSetReceives (returnSortedGuest B f i j ha) H) :
    ∃ e : ∀ t, Option B.carrier ↪ H.carrier t, ∀ g v,
      H.operate g (fun k => e (P.input g k) (v k)) = e (P.output g) (returnGuestRawOp B f i j g v) :=
  normalizedSortedSet_read _ _ _ _ H hr
end BinaryCopy

def returnArguments {P : SortedOperationSignature.{u}} {X : P.sorts → Type u} (d : ∀ t, X t)
    (f : P.Sym) (i j : Fin (P.arity f)) (x : X (P.input f i)) (y : X (P.input f j)) :
    ∀ k, X (P.input f k) :=
  fun k => if h : i = k then h ▸ x else if h : j = k then h ▸ y else d (P.input f k)

theorem returnArguments_i {P : SortedOperationSignature.{u}} {X : P.sorts → Type u} (d : ∀ t, X t)
    (f : P.Sym) (i j : Fin (P.arity f)) (x : X (P.input f i)) (y : X (P.input f j)) :
    returnArguments d f i j x y i = x := by simp [returnArguments]

theorem returnArguments_j {P : SortedOperationSignature.{u}} {X : P.sorts → Type u} (d : ∀ t, X t)
    (f : P.Sym) (i j : Fin (P.arity f)) (hne : i ≠ j) (x : X (P.input f i)) (y : X (P.input f j)) :
    returnArguments d f i j x y j = y := by simp [returnArguments,hne]

theorem returnArguments_map {P : SortedOperationSignature.{u}} {X Y : P.sorts → Type u}
    (d : ∀ t, X t) (e : ∀ t, X t → Y t)
    (f : P.Sym) (i j : Fin (P.arity f)) (x : X (P.input f i)) (y : X (P.input f j)) :
    returnArguments (fun t => e t (d t)) f i j (e (P.input f i) x) (e (P.input f j) y) =
      (fun k => e (P.input f k) (returnArguments d f i j x y k)) := by
  funext k
  by_cases h : i = k
  · subst k
    simp only [returnArguments_i]
  · by_cases g : j = k
    · subst k
      simp only [returnArguments_j _ _ _ _ h]
    · simp only [returnArguments,dite_eq_right h,dite_eq_right g]

#print axioms returnGuestRoute_some
end
end IU.Root.Ch17.JointGroups
