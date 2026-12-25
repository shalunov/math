import PID.Binary

/-! Binary operations recovered along return paths. Adapted from
JointGroupsSorted{Routes,RouteTerms,ReturnGuest,ReturnBank}Exact in
shalunov/math 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, verified/.
Only finitely many dummy parameters are used, even in countable signatures. -/

open scoped Cardinal Classical
universe u
namespace PIDVariant
noncomputable section

inductive SortedRoute (P : Signature.{u}) (s : P.sorts) : P.sorts → ℕ → Prop where
  | start : SortedRoute P s s 0
  | append (f : P.Sym) (i : Fin (P.arity f)) {n : ℕ} :
      SortedRoute P s (P.input f i) n → SortedRoute P s (P.output f) (n+1)

def SortedReach (P : Signature.{u}) (s t : P.sorts) : Prop :=
  ∃ n, SortedRoute P s t n

def SortedReturns (P : Signature.{u}) : Prop :=
  ∃ (f : P.Sym) (i j : Fin (P.arity f)), i ≠ j ∧
    SortedReach P (P.output f) (P.input f i) ∧ SortedReach P (P.output f) (P.input f j)

abbrev IncomingSortEnd (P : Signature.{u}) (t : P.sorts) :=
  Σ f : P.Sym, { _i : Fin (P.arity f) // P.output f = t }

section Shortest
variable {P : Signature.{u}} (s : P.sorts)

def sortHeight (t : P.sorts) : ℕ :=
  if h : SortedReach P s t then Nat.find h else 0

theorem sortHeight_spec {t : P.sorts} (h : SortedReach P s t) :
    SortedRoute P s t (sortHeight s t) := by
  simpa only [sortHeight,dite_eq_left h] using Nat.find_spec h

theorem sortHeight_min {t : P.sorts} {n : ℕ} (hp : SortedRoute P s t n) :
    sortHeight s t ≤ n := by
  have h : SortedReach P s t := ⟨n,hp⟩
  simpa only [sortHeight,dite_eq_left h] using Nat.find_min' h hp

theorem sortHeight_root : sortHeight (P:=P) s s = 0 :=
  Nat.eq_zero_of_le_zero (sortHeight_min s SortedRoute.start)

theorem sortHeight_zero {t : P.sorts} (h : SortedReach P s t) (h0 : sortHeight s t = 0) :
    t = s := by
  have hp := sortHeight_spec s h
  rw [h0] at hp
  cases hp
  rfl

theorem route_incoming_exists {t : P.sorts} {n : ℕ} (hp : SortedRoute P s t (n+1)) :
    ∃ e : IncomingSortEnd P t, SortedRoute P s (P.input e.1 e.2.val) n := by
  cases hp with
  | append f i h => exact ⟨⟨f,⟨i,rfl⟩⟩,h⟩

theorem shortest_incoming_exists {t : P.sorts} (h : SortedReach P s t) (hne : t ≠ s) :
    ∃ e : IncomingSortEnd P t,
      SortedReach P s (P.input e.1 e.2.val) ∧ sortHeight s (P.input e.1 e.2.val) < sortHeight s t := by
  cases he : sortHeight s t with
  | zero => exact (hne (sortHeight_zero s h he)).elim
  | succ n =>
    have hp := sortHeight_spec s h
    rw [he] at hp
    obtain ⟨e,hr⟩ := route_incoming_exists s hp
    exact ⟨e,⟨n,hr⟩,Nat.lt_succ_of_le (sortHeight_min s hr)⟩

def treeIncoming (t : P.sorts) : Option (IncomingSortEnd P t) :=
  if h : SortedReach P s t ∧ t ≠ s then some (shortest_incoming_exists s h.1 h.2).choose else none

theorem treeIncoming_root : treeIncoming (P:=P) s s = none := by simp [treeIncoming]

theorem treeIncoming_real {t : P.sorts} (h : SortedReach P s t) (hne : t ≠ s) :
    ∃ e : IncomingSortEnd P t, treeIncoming s t = some e ∧
      SortedReach P s (P.input e.1 e.2.val) ∧ sortHeight s (P.input e.1 e.2.val) < sortHeight s t := by
  exact ⟨_,by simp only [treeIncoming,dite_eq_left (And.intro h hne)],(shortest_incoming_exists s h hne).choose_spec⟩
end Shortest

def typedRouteArgs {P : Signature.{u}} {X : P.sorts → Type u}
    (d : ∀ t, X t) (f : P.Sym) (i : Fin (P.arity f)) (x : X (P.input f i)) :
    ∀ j, X (P.input f j) :=
  fun j => if h : i = j then h ▸ x else d (P.input f j)

theorem typedRouteArgs_at {P : Signature.{u}} {X : P.sorts → Type u}
    (d : ∀ t, X t) (f : P.Sym) (i : Fin (P.arity f)) (x : X (P.input f i)) :
    typedRouteArgs d f i x i = x := by simp [typedRouteArgs]

theorem typedRouteArgs_map {P : Signature.{u}} {X Y : P.sorts → Type u}
    (d : ∀ t, X t) (e : ∀ t, X t → Y t) (f : P.Sym) (i : Fin (P.arity f)) (x : X (P.input f i)) :
    typedRouteArgs (fun t => e t (d t)) f i (e (P.input f i) x) =
      (fun j => e (P.input f j) (typedRouteArgs d f i x j)) := by
  funext j
  by_cases h : i = j
  · subst j
    simp only [typedRouteArgs_at]
  · simp only [typedRouteArgs,dite_eq_right h]

section Eval
variable {P : Signature.{u}} {X : P.sorts → Type u}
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

def routeDummySorts {P : Signature.{u}} (s : P.sorts) : ℕ → P.sorts → Finset P.sorts
  | 0,t => {t}
  | n+1,t =>
    match treeIncoming s t with
    | none => {t}
    | some a => insert t ((Finset.univ.image (P.input a.1)) ∪ routeDummySorts s n (P.input a.1 a.2.val))

section Support
variable {P : Signature.{u}} {X : P.sorts → Type u}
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

section BinaryCopy
variable {P : Signature.{u}} {a : Cardinal.{u}} (B : Binary a)
variable (f : P.Sym) (i j : Fin (P.arity f))

def returnGuestRawOp (g : P.Sym) (v : Fin (P.arity g) → Option B.X) : Option B.X :=
  if h : f = g then
    (v (h ▸ i)).bind (fun x => (v (h ▸ j)).map (B.mul x))
  else if h : ∃ k, treeIncoming (P.output f) (P.output g) = some ⟨g,⟨k,rfl⟩⟩ then v h.choose
  else none

theorem returnGuestRawOp_at (v : Fin (P.arity f) → Option B.X) :
    returnGuestRawOp B f i j f v = (v i).bind (fun x => (v j).map (B.mul x)) := by
  simp [returnGuestRawOp]

theorem returnGuestRawOp_forward (g : P.Sym) (k : Fin (P.arity g))
    (h : treeIncoming (P.output f) (P.output g) = some ⟨g,⟨k,rfl⟩⟩)
    (v : Fin (P.arity g) → Option B.X) :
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
    (hr : SortedReach P (P.output f) t) (hn : sortHeight (P.output f) t ≤ n) (x : B.X) :
    evaluateSortRoute (X:=fun _ => Option B.X) (returnGuestRawOp B f i j)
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

theorem returnGuestCarrier_card (ha : ℵ₀ ≤ a) : Cardinal.mk (Option B.X) ≤ a := by
  rw [Cardinal.mk_option]
  exact (add_le_add B.size (Cardinal.one_le_aleph0.trans ha)).trans_eq (Cardinal.add_eq_self ha)

def returnSortedGuest (ha : ℵ₀ ≤ a) : Sets P a :=
  ⟨fun _ => Option B.X, fun _ => returnGuestCarrier_card B ha, fun _ => ⟨none⟩,
    returnGuestRawOp B f i j⟩

theorem returnSortedGuest_reads {b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (H : Sets P b)
    (hr : SetReceives (returnSortedGuest B f i j ha) H) :
    ∃ e : ∀ t, Option B.X ↪ H.X t, ∀ g v,
      H.op g (fun k => e (P.input g k) (v k)) = e (P.output g) (returnGuestRawOp B f i j g v) :=
  hr
end BinaryCopy

def returnArguments {P : Signature.{u}} {X : P.sorts → Type u} (d : ∀ t, X t)
    (f : P.Sym) (i j : Fin (P.arity f)) (x : X (P.input f i)) (y : X (P.input f j)) :
    ∀ k, X (P.input f k) :=
  fun k => if h : i = k then h ▸ x else if h : j = k then h ▸ y else d (P.input f k)

theorem returnArguments_i {P : Signature.{u}} {X : P.sorts → Type u} (d : ∀ t, X t)
    (f : P.Sym) (i j : Fin (P.arity f)) (x : X (P.input f i)) (y : X (P.input f j)) :
    returnArguments d f i j x y i = x := by simp [returnArguments]

theorem returnArguments_j {P : Signature.{u}} {X : P.sorts → Type u} (d : ∀ t, X t)
    (f : P.Sym) (i j : Fin (P.arity f)) (hne : i ≠ j) (x : X (P.input f i)) (y : X (P.input f j)) :
    returnArguments d f i j x y j = y := by simp [returnArguments,hne]

theorem returnArguments_map {P : Signature.{u}} {X Y : P.sorts → Type u}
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

section Decode
variable {P : Signature.{u}} {a b : Cardinal.{u}}
variable (f : P.Sym) (i j : Fin (P.arity f))

def returnParameterSorts : Finset P.sorts :=
  (Finset.univ.image (P.input f)) ∪
    (routeDummySorts (P.output f) (sortHeight (P.output f) (P.input f i)) (P.input f i) ∪
     routeDummySorts (P.output f) (sortHeight (P.output f) (P.input f j)) (P.input f j))

variable (H : Sets P b)

abbrev ReturnParameterGuess := ∀ s : returnParameterSorts f i j, H.X s.val

def returnDefault (s : P.sorts) : H.X s := (H.inh s).some

def returnParameterRead (v : ReturnParameterGuess f i j H) (s : P.sorts) : H.X s :=
  if h : s ∈ returnParameterSorts f i j then v ⟨s,h⟩ else returnDefault H s

def evaluatedReturn (d : ∀ s, H.X s) (s : P.sorts) (x : H.X (P.output f)) : H.X s :=
  evaluateSortRoute H.op d (P.output f) x (sortHeight (P.output f) s) s

def returnTerm (d : ∀ s, H.X s) (x y : H.X (P.output f)) : H.X (P.output f) :=
  H.op f (returnArguments d f i j (evaluatedReturn f H d (P.input f i) x)
    (evaluatedReturn f H d (P.input f j) y))

theorem returnTerm_uses (d d' : ∀ s, H.X s)
    (h : ∀ s ∈ returnParameterSorts f i j, d s = d' s) (x y : H.X (P.output f)) :
    returnTerm f i j H d x y = returnTerm f i j H d' x y := by
  have hL : evaluatedReturn f H d (P.input f i) x = evaluatedReturn f H d' (P.input f i) x :=
    by
      unfold evaluatedReturn
      exact evaluateSortRoute_uses H.op d d' (P.output f) x _ _ (fun s hs =>
        h s (Finset.mem_union_right _ (Finset.mem_union_left _ hs)))
  have hR : evaluatedReturn f H d (P.input f j) y = evaluatedReturn f H d' (P.input f j) y :=
    by
      unfold evaluatedReturn
      exact evaluateSortRoute_uses H.op d d' (P.output f) y _ _ (fun s hs =>
        h s (Finset.mem_union_right _ (Finset.mem_union_right _ hs)))
  unfold returnTerm
  rw [hL,hR]
  congr 1
  funext k
  by_cases hik : i = k
  · simp only [returnArguments,dite_eq_left hik]
  · by_cases hjk : j = k
    · simp only [returnArguments,dite_eq_right hik,dite_eq_left hjk]
    · simp only [returnArguments,dite_eq_right hik,dite_eq_right hjk]
      exact h (P.input f k) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem returnTerm_recovers (B : Binary a) (hne : i ≠ j)
    (hi : SortedReach P (P.output f) (P.input f i)) (hj : SortedReach P (P.output f) (P.input f j))
    (e : ∀ t, Option B.X ↪ H.X t)
    (he : ∀ g v, H.op g (fun k => e (P.input g k) (v k)) =
      e (P.output g) (returnGuestRawOp B f i j g v)) (x y : B.X) :
    returnTerm f i j H (fun t => e t none) (e (P.output f) (some x)) (e (P.output f) (some y)) =
      e (P.output f) (some (B.mul x y)) := by
  have hOne (s : P.sorts) (hr : SortedReach P (P.output f) s) (z : B.X) :
      evaluatedReturn f H (fun t => e t none) s (e (P.output f) (some z)) = e s (some z) := by
    unfold evaluatedReturn
    rw [evaluateSortRoute_maps (returnGuestRawOp B f i j) (fun _ => none) (P.output f) (some z)
      H.op (fun t w => e t w) he]
    rw [returnGuestRoute_some B f i j _ s hr le_rfl]
  unfold returnTerm
  rw [hOne _ hi,hOne _ hj,returnArguments_map (X:=fun _ => Option B.X)
    (fun _ => none) (fun t z => e t z),he,returnGuestRawOp_at,
    returnArguments_i,returnArguments_j _ _ _ _ hne]
  rfl

theorem returnGuesses_card (hb : ℵ₀ ≤ b) : Cardinal.mk (ReturnParameterGuess f i j H) ≤ b := by
  rw [ReturnParameterGuess, Cardinal.mk_pi]
  apply (Cardinal.prod_le_prod _ (fun _ : returnParameterSorts f i j => b) (fun s => H.size s.val)).trans
  rw [Cardinal.prod_const',Cardinal.mk_fintype,Cardinal.power_natCast]
  exact Cardinal.power_nat_le hb

abbrev ReturnBankCarrier := ReturnParameterGuess f i j H × H.X (P.output f)

def returnBankProduct (x y : ReturnBankCarrier f i j H) : ReturnBankCarrier f i j H :=
  if x.1 = y.1 then (x.1,returnTerm f i j H (returnParameterRead f i j H x.1) x.2 y.2) else x

theorem returnBank_bound (hb : ℵ₀ ≤ b) : Cardinal.mk (ReturnBankCarrier f i j H) ≤ b :=
  binary_pair_bound hb (returnGuesses_card f i j H hb) (H.size _)

def returnBinaryBank (hb : ℵ₀ ≤ b) : Binary b :=
  ⟨ReturnBankCarrier f i j H, returnBank_bound f i j H hb,
    ⟨(fun s => returnDefault H s.val, returnDefault H (P.output f))⟩, returnBankProduct f i j H⟩

theorem returnBank_receives (ha : ℵ₀ ≤ a) (hb : ℵ₀ ≤ b) (B : Binary a)
    (hne : i ≠ j) (hi : SortedReach P (P.output f) (P.input f i)) (hj : SortedReach P (P.output f) (P.input f j))
    (h : SetReceives (returnSortedGuest B f i j ha) H) :
    BinaryReceives B (returnBinaryBank f i j H hb) := by
  obtain ⟨e,he⟩ := returnSortedGuest_reads B f i j ha H h
  let v : ReturnParameterGuess f i j H := fun s => e s.val none
  let embed : B.X ↪ ReturnBankCarrier f i j H :=
    ⟨fun x => (v,e (P.output f) (some x)),fun _ _ hxy =>
      Option.some.inj ((e (P.output f)).injective (congrArg Prod.snd hxy))⟩
  refine ⟨embed,fun x y => ?_⟩
  change returnBankProduct f i j H (embed x) (embed y) = embed (B.mul x y)
  change (if v = v then (v,returnTerm f i j H (returnParameterRead f i j H v)
    (e (P.output f) (some x)) (e (P.output f) (some y))) else _) = _
  simp only [ite_true]
  change (v,_) = (v,e (P.output f) (some (B.mul x y)))
  refine Prod.ext rfl ?_
  have hv : ∀ s ∈ returnParameterSorts f i j, returnParameterRead f i j H v s = e s none :=
    fun s hS => by simp only [returnParameterRead,dite_eq_left hS,v]
  rw [returnTerm_uses f i j H _ _ hv,returnTerm_recovers f i j H B hne hi hj e he]
end Decode

theorem binary_cover_of_sorted_return {P : Signature.{u}}
    {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (q : Cardinal.{u}) (hret : SortedReturns P) :
    SetCover P a b q → BinaryCover a b q := by
  obtain ⟨f,i,j,hne,hi,hj⟩ := hret
  rintro ⟨I,hI,H,hH⟩
  refine ⟨I,hI,fun k => returnBinaryBank f i j (H k) (ha.trans hab), fun B => ?_⟩
  obtain ⟨k,hk⟩ := hH (returnSortedGuest B f i j ha)
  exact ⟨k,returnBank_receives f i j (H k) ha (ha.trans hab) B hne hi hj hk⟩

#print axioms returnGuestRoute_some
#print axioms returnBank_receives
#print axioms binary_cover_of_sorted_return
end
end PIDVariant
