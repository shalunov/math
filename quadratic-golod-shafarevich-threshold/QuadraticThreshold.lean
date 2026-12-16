module
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.FreeAlgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Tactic.Linarith

@[expose] public section
/-!
# The sharp quadratic Golod–Shafarevich threshold, over every field

All quotients are of mathlib's free associative algebra by generated
two-sided ideals.  Degree and weight refer to its actual word basis.

* `uniform_witness`: one set of signed presentations works in every
  characteristic; every descending pair occurs exactly once.
* `threshold_quadratic` and `threshold_homogeneous`: exact minima.
* `minimum_weight`: least total support, allowing any relation count.
* `minimum_weight_at_count`: exact minimum with d independent relations.

These statements concern finite dimension, not the generic Hilbert series
or the least nilpotence index.
-/
set_option autoImplicit false
noncomputable section
universe u

/-!
A rule represents the difference of its head monomial and the monomials
in its tail.  The reduction arguments use only additive groups and the
relations in arbitrary two-sided word contexts.
-/
namespace Quadratic

structure Rule (α : Type) where
  head : α × α
  tail : List (α × α)
deriving DecidableEq

variable {α β : Type} {A : Type u} [AddCommGroup A]

def Rule.terms (r : Rule α) := r.head :: r.tail

def Rule.rename (g : α → β) (r : Rule α) : Rule β :=
  ⟨Prod.map g g r.head, r.tail.map (Prod.map g g)⟩

def At (F : List α → A) (p q : List α) : α × α → A := fun z =>
  F (p ++ z.1 :: z.2 :: q)

def Satisfies (R : List (Rule α)) (F : List α → A) : Prop :=
  ∀ r ∈ R, ∀ p q, At F p q r.head = (r.tail.map (fun z => At F p q z)).sum

def Kills (R : List (Rule α)) (N : ℕ) : Prop :=
  ∀ {B : Type u} [AddCommGroup B] (F : List α → B), Satisfies R F →
    ∀ w, N ≤ List.length w → F w = 0

theorem Satisfies.ctx {R : List (Rule α)} {F : List α → A}
    (h : Satisfies R F) (p q : List α) :
    Satisfies R (fun w => F (p ++ w ++ q)) := by
  intro r hr l t
  simpa [At, List.append_assoc, Function.comp_def]
    using h r hr (p ++ l) (t ++ q)

theorem Satisfies.rename {R : List (Rule α)} {S : List (Rule β)} {F : List β → A}
    (h : Satisfies S F) {g : α → β} (hg : ∀ r ∈ R, r.rename g ∈ S) :
    Satisfies R (fun w => F (w.map g)) := by
  intro r hr p q
  simpa [At, Rule.rename, List.map_map, Function.comp_def]
    using h (r.rename g) (hg r hr) (p.map g) (q.map g)

end Quadratic

/-! The two seed algebras; their reductions are valid in every characteristic. -/
namespace Quadratic

variable {A : Type u} [AddCommGroup A]

inductive One | u deriving DecidableEq
inductive Two | u | b deriving DecidableEq
inductive Three | u | x | y deriving DecidableEq

def One.rules : List (Rule One) := [⟨(.u, .u), []⟩]

theorem One.kills : Kills.{u} One.rules 2 := by
  intro B _ F h w hw
  match w with
  | .u :: .u :: q => simpa [At] using h ⟨(.u, .u), []⟩ (by simp [rules]) [] q
  | [] | [_] => simp at hw

namespace Two

def rules : List (Rule Two) := [⟨(u, u), []⟩, ⟨(b, b), [(b, u)]⟩]

theorem kills : Kills.{u} rules 4 := by
  intro B _ F h w hw
  have uu (p q) : F (p ++ u :: u :: q) = 0 := by
    simpa [At] using h ⟨(u,u), []⟩ (by simp [rules]) p q
  have bb (p q) : F (p ++ b :: b :: q) = F (p ++ b :: u :: q) := by
    simpa [At] using h ⟨(b,b), [(b,u)]⟩ (by simp [rules]) p q
  have bbb (p q) : F (p ++ b :: b :: b :: q) = 0 := by
    calc F (p ++ b :: b :: b :: q) = F (p ++ b :: b :: u :: q) := by
          simpa using bb (p ++ [b]) q
      _ = F (p ++ b :: u :: u :: q) := bb _ _
      _ = 0 := by simpa using uu (p ++ [b]) q
  have bub (p q) : F (p ++ b :: u :: b :: q) = 0 :=
    (bb p (b :: q)).symm.trans (bbb p q)
  have bp (p i j q) : F (p ++ b :: i :: j :: q) = 0 := by
    cases i <;> cases j
    · simpa using uu (p ++ [b]) q
    · exact bub _ _
    · rw [bb]; simpa using uu (p ++ [b]) q
    · exact bbb _ _
  match w with
  | b :: i :: j :: k :: q => exact bp [] i j (k :: q)
  | u :: b :: i :: j :: q => exact bp [u] i j q
  | u :: u :: i :: j :: q => exact uu [] (i :: j :: q)
  | [] | [_] | [_,_] | [_,_,_] => simp at hw

end Two

namespace Three
def rules : List (Rule Three) :=
  [⟨(x,x), [(u,u)]⟩, ⟨(y,x), [(x,u),(y,y)]⟩, ⟨(y,u), []⟩]

variable {F : List Three → A} (h : Satisfies rules F)
include h

lemma xx (p q) : F (p ++ x :: x :: q) = F (p ++ u :: u :: q) := by
  simpa [At] using h ⟨(x,x), [(u,u)]⟩ (by simp [rules]) p q

lemma yx (p q) : F (p ++ y :: x :: q) =
    F (p ++ x :: u :: q) + F (p ++ y :: y :: q) := by
  simpa [At] using h ⟨(y,x), [(x,u),(y,y)]⟩ (by simp [rules]) p q

lemma yu (p q) : F (p ++ y :: u :: q) = 0 := by
  simpa [At] using h ⟨(y,u), []⟩ (by simp [rules]) p q

lemma xuu (p q) : F (p ++ x :: u :: u :: q) = F (p ++ u :: u :: x :: q) := by
  calc F _ = F (p ++ x :: x :: x :: q) := by simpa using (xx h (p ++ [x]) q).symm
    _ = _ := xx h _ _

lemma yxx (p q) : F (p ++ y :: x :: x :: q) = 0 := by
  calc F _ = F (p ++ y :: u :: u :: q) := by simpa using xx h (p ++ [y]) q
    _ = _ := yu h _ _

lemma xuuu (p q) : F (p ++ x :: u :: u :: u :: q) = 0 := by
  have e := yx h p (x :: x :: q)
  rw [yxx h] at e
  have yyxx : F (p ++ y :: y :: x :: x :: q) = 0 := by simpa using yxx h (p ++ [y]) q
  rw [yyxx, add_zero] at e
  calc F _ = F (p ++ x :: u :: x :: x :: q) := by simpa using (xx h (p ++ [x,u]) q).symm
    _ = _ := e.symm

lemma u5 (p q) : F (p ++ u :: u :: u :: u :: u :: q) = 0 := by
  rw [← xx h]
  simpa using xuuu h (p ++ [x]) q

lemma yyx (p q) : F (p ++ y :: y :: x :: q) =
    F (p ++ u :: u :: x :: q) + F (p ++ y :: y :: y :: q) := by
  have e : F (p ++ y :: x :: u :: q) = F (p ++ u :: u :: x :: q) := by
    rw [yx h, xuu h]
    have z : F (p ++ y :: y :: u :: q) = 0 := by simpa using yu h (p ++ [y]) q
    rw [z, add_zero]
  rw [← e]
  simpa using yx h (p ++ [y]) q

lemma yyyx (p q) : F (p ++ y :: y :: y :: x :: q) = F (p ++ y :: y :: y :: y :: q) := by
  simpa [yu h] using yyx h (p ++ [y]) q

lemma y5 (p q) : F (p ++ y :: y :: y :: y :: y :: q) = 0 := by
  calc F _ = F (p ++ y :: y :: y :: y :: x :: q) := by
        simpa using (yyyx h (p ++ [y]) q).symm
    _ = F (p ++ y :: y :: y :: x :: x :: q) := (yyyx h _ _).symm
    _ = _ := by simpa using yxx h (p ++ [y,y]) q

lemma xux (p q) : F (p ++ x :: u :: x :: q) +
    (F (p ++ u :: u :: x :: q) + F (p ++ y :: y :: y :: q)) = 0 := by
  rw [← yyx h, ← yx h, yxx h]

omit h
/-- Normal words are u^a y^c, u^a x y^c or u^a x u y^c. -/
inductive Normal : List Three → Prop
  | ys (c : ℕ) : Normal (List.replicate c y)
  | xs (c : ℕ) : Normal (x :: List.replicate c y)
  | xus (c : ℕ) : Normal (x :: u :: List.replicate c y)
  | us {w : List Three} : Normal w → Normal (u :: w)

def Rescue (F : List Three → A) (p w : List Three) : Prop :=
  F (p ++ w) ≠ 0 → ∃ t, Normal t ∧ t.length = w.length ∧ F (p ++ t) ≠ 0

lemma rescue_of_normal (p : List Three) {w} (hn : Normal w) : Rescue F p w :=
  fun hne => ⟨w, hn, rfl, hne⟩

lemma rescue_u {p w} (r : Rescue F (p ++ [u]) w) : Rescue F p (u :: w) := by
  intro hn
  obtain ⟨t,ht,hl,he⟩ := r (by simpa using hn)
  exact ⟨_, .us ht, by simp [hl], by simpa using he⟩

lemma rescue_eq {p w w'} (he : F (p ++ w) = F (p ++ w')) (hl : w'.length = w.length)
    (r : Rescue F p w') : Rescue F p w := by
  intro hn
  obtain ⟨t,ht,hL,hne⟩ := r (he ▸ hn)
  exact ⟨t, ht, hL.trans hl, hne⟩

include h
lemma rescue_x {w : List Three} (hn : Normal w) (p : List Three) :
    Rescue F p (x :: w) ∧ Rescue F p (x :: u :: w) := by
  induction hn generalizing p with
  | ys c => exact ⟨rescue_of_normal _ (.xs c), rescue_of_normal _ (.xus c)⟩
  | xs c =>
      constructor
      · exact rescue_eq (xx h p _) (by simp) (rescue_of_normal _ (.us (.us (.ys c))))
      · intro he
        by_cases ht : F (p ++ u :: u :: x :: List.replicate c y) = 0
        · have rem := xux h p (List.replicate c y)
          rw [ht,zero_add] at rem
          refine ⟨_, .ys (c+3), by simp, ?_⟩
          simp only [List.replicate_succ]
          intro bad
          rw [bad,add_zero] at rem
          exact he rem
        · exact ⟨_, .us (.us (.xs c)), by simp, ht⟩
  | xus c =>
      constructor
      · exact rescue_eq (xx h p _) (by simp) (rescue_of_normal _ (.us (.us (.us (.ys c)))))
      · intro he
        have ht : F (p ++ y :: y :: y :: u :: List.replicate c y) = 0 := by
          simpa using yu h (p ++ [y,y]) (List.replicate c y)
        have rem := xux h p (u :: List.replicate c y)
        refine ⟨_, .us (.us (.xus c)), by simp, ?_⟩
        intro bad
        rw [bad,ht,zero_add,add_zero] at rem
        exact he rem
  | @us w hn ih =>
      exact ⟨(ih p).2, rescue_eq (xuu h p w) (by simp)
        (rescue_u (rescue_u (ih _).1))⟩

lemma rescue_y {w : List Three} (hn : Normal w) (p : List Three) :
    Rescue F p (y :: w) := by
  cases hn with
  | ys c => exact rescue_of_normal _ (by exact Normal.ys (c+1))
  | xs c =>
      intro he
      by_cases ht : F (p ++ x :: u :: List.replicate c y) = 0
      · refine ⟨_, .ys (c+2), by simp, ?_⟩
        simp only [List.replicate_succ]
        intro bad
        apply he
        rw [yx h, ht, bad, zero_add]
      · exact ⟨_, .xus c, by simp, ht⟩
  | xus c =>
      have hz : F (p ++ y :: y :: u :: List.replicate c y) = 0 := by
        simpa using yu h (p ++ [y]) (List.replicate c y)
      refine rescue_eq (w' := u :: u :: x :: List.replicate c y) ?_ (by simp)
        (rescue_of_normal _ (.us (.us (.xs c))))
      rw [yx h,xuu h,hz,add_zero]
  | us _ => intro bad; exact (bad (yu h _ _)).elim

lemma rescue (p w : List Three) : Rescue F p w := by
  induction w generalizing p with
  | nil => exact rescue_of_normal _ (.ys 0)
  | cons a w ih =>
      intro hn
      obtain ⟨t,ht,hl,he⟩ := ih (p ++ [a]) (by simpa using hn)
      have r : Rescue F p (a :: t) := by
        cases a with
        | u => exact rescue_of_normal _ (.us ht)
        | x => exact (rescue_x h ht _).1
        | y => exact rescue_y h ht _
      obtain ⟨t',ht',hl',he'⟩ := r (by simpa using he)
      exact ⟨_, ht', by simpa [hl] using hl', he'⟩

omit h in
lemma Normal.shape {w : List Three} (hn : Normal w) :
    ∃ (a c : ℕ) (middle : List Three), middle.length ≤ 2 ∧
      w = List.replicate a u ++ middle ++ List.replicate c y := by
  induction hn with
  | ys c => exact ⟨0,c,[],by simp,rfl⟩
  | xs c => exact ⟨0,c,[x],by simp,rfl⟩
  | xus c => exact ⟨0,c,[x,u],by simp,rfl⟩
  | us _ ih =>
    obtain ⟨a,c,t,hl,rfl⟩ := ih
    exact ⟨a+1,c,t,hl,by simp [List.replicate_succ]⟩

lemma normal_bound {w : List Three} (hw : Normal w) (hn : F w ≠ 0) : w.length ≤ 10 := by
  obtain ⟨a,c,t,hl,rfl⟩ := hw.shape
  have ha : a < 5 := by
    by_contra! h'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h'
    apply hn
    simpa [List.replicate_add, List.append_assoc] using
      u5 h [] (List.replicate k u ++ t ++ List.replicate c y)
  have hc : c < 5 := by
    by_contra! h'
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h'
    apply hn
    simpa [List.replicate_add, List.append_assoc] using
      y5 h (List.replicate a u ++ t) (List.replicate k y)
  simp only [List.length_append, List.length_replicate]
  omega

omit h in
theorem kills : Kills.{u} rules 11 := by
  intro B _ G hg w hw
  by_contra hn
  obtain ⟨v,hv,hl,he⟩ := rescue hg [] w hn
  have := normal_bound hg hv he
  omega

end Three
end Quadratic

/-! Extending a presentation by two extremal letters. -/
namespace Quadratic

inductive Layer (α : Type) where
  | Y
  | X
  | old (c : α)
  deriving DecidableEq

namespace Layer

variable {α : Type} {A : Type u} [AddCommGroup A]

def Plain (w : List (Layer α)) := ∀ c ∈ w, c = Y ∨ c = X

def cross [DecidableEq α] (u b c : α) : Rule (Layer α) :=
  ⟨(old c, Y), (X, old c) ::
    if c = u then [(X,X)] else if c = b then [(Y,Y)] else []⟩

def extend [DecidableEq α] (R : List (Rule α)) (l : List α) (u b : α) :=
  R.map (Rule.rename old) ++ ⟨(X,Y), []⟩ :: l.map (cross u b)

structure Acts (F : List (Layer α) → A) (R : List (Rule α)) (u b : α) : Prop where
  retained : ∀ (p q : List (Layer α)),
    Satisfies R (fun w => F (p ++ w.map old ++ q))
  xy : ∀ p q, F (p ++ X :: Y :: q) = 0
  up : ∀ p q, F (p ++ old u :: Y :: q) =
       F (p ++ X :: old u :: q) + F (p ++ X :: X :: q)
  bp : ∀ p q, F (p ++ old b :: Y :: q) =
       F (p ++ X :: old b :: q) + F (p ++ Y :: Y :: q)
  basic : ∀ c, c ≠ u → c ≠ b → ∀ p q, F (p ++ old c :: Y :: q) =
       F (p ++ X :: old c :: q)

variable {R : List (Rule α)} {u b : α} {F : List (Layer α) → A} {N : ℕ}

lemma acts_of_extend [DecidableEq α] {l : List α} (hl : ∀ c, c ∈ l) (hub : u ≠ b)
    (h : Satisfies (extend R l u b) F) : Acts F R u b := by
  have mem (c) : cross u b c ∈ extend R l u b := by
    exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hl c,rfl⟩))
  constructor
  · intro p q
    exact (h.ctx p q).rename (by
      intro r hr
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hr,rfl⟩))
  · intro p q
    simpa [At] using h ⟨(X,Y), []⟩ (List.mem_append_right _ (.head _)) p q
  · intro p q
    simpa [At, cross] using h _ (mem u) p q
  · intro p q
    simpa [At, cross, hub.symm] using h _ (mem b) p q
  · intro c hu hb p q
    simpa [At, cross, hu, hb] using h _ (mem c) p q

variable (a : Acts F R u b)
include a

lemma Acts.power (c : α) (z : Layer α) (hz : z = X ∨ z = Y)
    (hc : ∀ p q, F (p ++ old c :: Y :: q) =
       F (p ++ X :: old c :: q) + F (p ++ z :: z :: q))
    (p q : List (Layer α)) (j : ℕ) :
    F (p ++ old c :: (List.replicate (j+1) Y ++ q)) =
      F (p ++ (List.replicate (j+1) X ++ old c :: q)) +
      F (p ++ (List.replicate (j+2) z ++ q)) := by
  induction j generalizing p q with
  | zero => exact hc p q
  | succ k ih =>
    have aux := ih (p ++ [X]) q
    simp only [List.append_assoc, List.cons_append, List.nil_append] at aux
    simp only [List.replicate_succ (n := k+1), List.replicate_succ (n := k+2),
      List.cons_append]
    rw [hc, aux]
    rcases hz with rfl | rfl
    · have e : F (p ++ X :: X :: (List.replicate (k+1) Y ++ q)) = 0 := by
        have h := a.xy (p ++ [X]) (List.replicate k Y ++ q)
        rw [List.append_assoc] at h
        exact h
      rw [e,add_zero]
      simp [List.replicate_succ]
    · have e : F (p ++ X :: (List.replicate (k+2) Y ++ q)) = 0 := by
        exact a.xy p (List.replicate (k+1) Y ++ q)
      rw [e,add_zero]

lemma Acts.old_vanish (hr : Kills.{u} R N) (p q) (w : List α) (hw : N ≤ w.length) :
    F (p ++ w.map old ++ q) = 0 := hr _ (a.retained p q) w hw

lemma Acts.power_vanish (hr : Kills.{u} R N) (p q : List (Layer α)) (j : ℕ)
    (s t : List α) (z : Layer α) (hz : z = X ∨ z = Y)
    (hl : 2*N ≤ s.length + t.length + j + 1) :
    F ((p ++ s.map old) ++ (List.replicate (j+1) z ++ (t.map old ++ q))) = 0 := by
  induction j generalizing s t z with
  | zero =>
    by_cases hs : N ≤ s.length
    · exact a.old_vanish hr p _ s hs
    · have ht : N ≤ t.length := by omega
      have e := a.old_vanish hr (p ++ s.map old ++ [z]) q t ht
      simpa only [List.append_assoc, List.replicate_succ, List.replicate_zero] using e
  | succ k ih =>
    obtain ⟨c,hc⟩ : ∃ c, ∀ p q, F (p ++ old c :: Y :: q) =
        F (p ++ X :: old c :: q) + F (p ++ z :: z :: q) := by
      rcases hz with rfl | rfl
      · exact ⟨u, a.up⟩
      · exact ⟨b, a.bp⟩
    have H := a.power c z hz hc (p ++ s.map old) (t.map old ++ q) k
    have lhs := ih (s ++ [c]) t Y (.inr rfl) (by simp; omega)
    have rhs := ih s (c :: t) X (.inl rfl) (by simp; omega)
    rw [List.map_append, ← List.append_assoc] at lhs
    simp only [List.append_assoc, List.map_cons, List.map_nil, List.cons_append,
       List.nil_append] at lhs rhs H ⊢
    rw [lhs, rhs, zero_add] at H
    exact H.symm

omit a in
lemma xy_shape (xy : ∀ p q, F (p ++ X :: Y :: q) = 0) {w : List (Layer α)} (h : Plain w) (p q)
    (hn : F (p ++ w ++ q) ≠ 0) :
    ∃ i j, w = List.replicate i Y ++ List.replicate j X := by
  induction w generalizing p with
  | nil => exact ⟨0,0,rfl⟩
  | cons z w ih =>
    have he : F (p ++ [z] ++ w ++ q) ≠ 0 := by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hn
    obtain ⟨i,j,rfl⟩ := ih (fun c hc => h c (.tail _ hc)) (p ++ [z]) he
    rcases h z (.head _) with rfl | rfl
    · exact ⟨i+1,j,by simp [List.replicate_succ]⟩
    · cases i with
      | zero => exact ⟨0,j+1,rfl⟩
      | succ i =>
        apply False.elim
        apply hn
        rw [List.append_assoc]
        exact xy p ((List.replicate i Y ++ List.replicate j X) ++ q)

lemma Acts.plain_vanish (hr : Kills.{u} R N) (hN : 1 ≤ N) (p q) (w : List (Layer α))
    (h : Plain w) (hw : 4*N - 1 ≤ w.length) : F (p ++ w ++ q) = 0 := by
  by_contra hn
  obtain ⟨i,j,rfl⟩ := xy_shape a.xy h p q hn
  simp only [List.length_append, List.length_replicate] at hw
  apply hn
  have block (n : ℕ) (h : 2*N ≤ n) (z : Layer α) (hz : z = X ∨ z = Y)
      (l r : List (Layer α)) : F (l ++ List.replicate n z ++ r) = 0 := by
    cases n with
    | zero => omega
    | succ n =>
      have e := a.power_vanish hr l r n [] [] z hz (by simp; omega)
      simpa only [List.map_nil, List.append_nil, List.nil_append, List.append_assoc] using e
  by_cases hi : 2*N ≤ i
  · simpa only [List.append_assoc] using block i hi Y (.inr rfl) p (List.replicate j X ++ q)
  · rw [← List.append_assoc p _ _]
    exact block j (by omega) X (.inl rfl) (p ++ List.replicate i Y) q

end Layer
end Quadratic

/-! Homogeneous filtration by the number of old letters.  A masked response
is the associated graded piece above a fixed total-degree threshold. -/
namespace Quadratic.Layer

variable {α : Type} {A : Type u} [AddCommGroup A] {R : List (Rule α)}
  {F G : List (Layer α) → A} {u b : α} {D r : ℕ}

def isOld : Layer α → Bool
  | old _ => true
  | _ => false

def degree (w : List (Layer α)) := w.countP isOld

@[simp] lemma degree_append (w t : List (Layer α)) :
    degree (w ++ t) = degree w + degree t := List.countP_append

@[simp] lemma degree_old (c : α) (w : List (Layer α)) :
    degree (old c :: w) = degree w + 1 := by simp [degree,List.countP_cons,isOld]
@[simp] lemma degree_X (w : List (Layer α)) :
    degree (X :: w) = degree w := by simp [degree,isOld]
@[simp] lemma degree_Y (w : List (Layer α)) :
    degree (Y :: w) = degree w := by simp [degree,isOld]

def mask (F : List (Layer α) → A) (D r : ℕ) (w : List (Layer α)) : A :=
  if D ≤ w.length ∧ degree w = r then F w else 0

def oldAt (G : List (Layer α) → A) (p q : List (Layer α)) (z : α × α) :=
  G (p ++ old z.1 :: old z.2 :: q)

structure Graded (G : List (Layer α) → A) (R : List (Rule α)) : Prop where
  retained : ∀ r ∈ R, ∀ p q,
      oldAt G p q r.head = (r.tail.map (fun z => oldAt G p q z)).sum
  xy : ∀ p q, G (p ++ X :: Y :: q) = 0
  slide : ∀ (c : α) p q, G (p ++ old c :: Y :: q) = G (p ++ X :: old c :: q)

lemma Acts.graded (a : Acts F R u b)
    (ih : ∀ w, D ≤ List.length w → degree w < r → F w = 0) :
    Graded (mask F D r) R := by
  constructor
  · intro l hl p q
    simp only [oldAt,mask,List.length_append,List.length_cons,degree_append,degree_old]
    by_cases h : D ≤ p.length + (q.length + 1 + 1) ∧ degree p + (degree q + 1 + 1) = r
    · simp only [ite_eq_left h]
      simpa only [At,List.nil_append,List.map_cons,List.map_nil,List.append_assoc,
        List.cons_append] using a.retained p q l hl [] []
    · simp only [ite_eq_right h]
      exact (List.sum_eq_zero (fun x hx => by
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
        rfl)).symm
  · intro p q
    simp [mask,a.xy]
  · intro c p q
    simp only [mask,List.length_append,List.length_cons,degree_append,degree_X,degree_Y,degree_old]
    by_cases h : D ≤ p.length + (q.length + 1 + 1) ∧ degree p + (degree q + 1) = r
    · simp only [ite_eq_left h]
      by_cases hu : c = u
      · have e := ih (p ++ X :: X :: q) (by simpa using h.1) (by simp; omega)
        rw [hu,a.up,e,add_zero]
      by_cases hb : c = b
      · have e := ih (p ++ Y :: Y :: q) (by simpa using h.1) (by simp; omega)
        rw [hb,a.bp,e,add_zero]
      exact a.basic c hu hb p q
    · simp only [ite_eq_right h]

variable (g : Graded G R)
include g

lemma Graded.power (c : α) (i : ℕ) (p q : List (Layer α)) :
    G (p ++ old c :: (List.replicate i Y ++ q)) =
    G (p ++ (List.replicate i X ++ old c :: q)) := by
  induction i generalizing p with
  | zero => rfl
  | succ i ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [g.slide]
    have e := ih (p ++ [X])
    rw [List.append_assoc, List.append_assoc] at e
    exact e

/-- A fixed pure gap between two letters can be moved to the outsides,
uniformly for every pair of old letters. The zero case uses the context XY. -/
lemma Graded.squeeze (p w q : List (Layer α)) (hw : Plain w) :
    ∃ p' q', ∀ z : α × α, G (p ++ old z.1 :: (w ++ old z.2 :: q)) = oldAt G p' q' z := by
  by_cases hn : ∃ z : α × α, G (p ++ old z.1 :: (w ++ old z.2 :: q)) ≠ 0
  · obtain ⟨z,he⟩ := hn
    obtain ⟨i,j,rfl⟩ := xy_shape g.xy hw (p ++ [old z.1]) (old z.2 :: q) (by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he)
    refine ⟨p ++ List.replicate i X, List.replicate j Y ++ q, ?_⟩
    intro t
    rw [List.append_assoc, g.power]
    unfold oldAt
    have e := g.power t.2 j (p ++ List.replicate i X ++ [old t.1]) q
    simp only [List.append_assoc,List.cons_append,List.nil_append] at e ⊢
    exact e.symm
  · push Not at hn
    refine ⟨[X,Y], [], fun z => ?_⟩
    exact (hn z).trans (g.xy [] [old z.1,old z.2]).symm

omit g

def fill (d : ℕ → List (Layer α)) : List α → List (Layer α)
  | [] => []
  | c :: w => old c :: (d 0 ++ fill (fun i => d (i+1)) w)

lemma fill_append (d : ℕ → List (Layer α)) (s t : List α) :
    fill d (s ++ t) = fill d s ++ fill (fun i => d (i + s.length)) t := by
  induction s generalizing d with
  | nil => simp [fill]
  | cons c w ih => simp [fill, ih, List.append_assoc, Nat.add_assoc]

lemma decorate (w : List (Layer α)) :
    ∃ (p : List (Layer α)) (d : ℕ → List (Layer α)) (v : List α),
       Plain p ∧ (∀ i, Plain (d i)) ∧ v.length = degree w ∧ w = p ++ fill d v := by
  induction w with
  | nil => exact ⟨[],fun _ => [],[],by simp [Plain],by simp [Plain],rfl,rfl⟩
  | cons z w ih =>
    obtain ⟨p,d,v,hp,hd,hl,rfl⟩ := ih
    cases z with
    | X =>
      refine ⟨X :: p,d,v,?_,hd,by rw [degree_X]; exact hl,rfl⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|h
      · exact .inr rfl
      · exact hp c h
    | Y =>
      refine ⟨Y :: p,d,v,?_,hd,by rw [degree_Y]; exact hl,rfl⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|h
      · exact .inl rfl
      · exact hp c h
    | old c =>
      refine ⟨[],(fun | 0 => p | i+1 => d i),c::v,by simp [Plain],?_,?_,rfl⟩
      · rintro (_|i)
        · exact hp
        · exact hd i
      · rw [List.length_cons,degree_old,hl]

include g

lemma Graded.decorated (p : List (Layer α)) (d : ℕ → List (Layer α)) (hd : ∀ i, Plain (d i)) :
    Satisfies R (fun v => G (p ++ fill d v)) := by
  intro t ht l q
  let D := fun i => d (i + l.length)
  let q' := D 1 ++ fill (fun i => D (i+1+1)) q
  obtain ⟨p',q'',he⟩ := g.squeeze (p ++ fill d l) (D 0) q' (hd _)
  have e (z : α × α) : At (fun v => G (p ++ fill d v)) l q z = oldAt G p' q'' z := by
    dsimp only [At]
    rw [fill_append, ← List.append_assoc]
    exact he z
  simp only [e]
  exact g.retained _ ht p' q''

lemma Graded.old_bound {N : ℕ} (hr : Kills.{u} R N) (w : List (Layer α)) (hn : G w ≠ 0) :
    degree w < N := by
  obtain ⟨p,d,v,_,hd,hl,hw⟩ := decorate w
  by_contra! h
  apply hn
  rw [hw]
  exact hr _ (g.decorated p d hd) v (by omega)

omit g

lemma gap_bound {L : ℕ} (hz : ∀ p q w, Plain w → L ≤ List.length w → F (p ++ w ++ q) = 0)
    (l p : List (Layer α)) (d : ℕ → List (Layer α)) (v : List α)
    (hp : Plain p) (hd : ∀ i, Plain (d i)) (hn : F (l ++ p ++ fill d v) ≠ 0) :
    (p ++ fill d v).length < (v.length + 1) * L := by
  induction v generalizing l p d with
  | nil =>
    have h : p.length < L := by
      by_contra! h
      exact hn (hz l _ p hp h)
    simpa [fill] using h
  | cons c w ih =>
    have h : p.length < L := by
      by_contra! h
      exact hn (hz l _ p hp h)
    have hb := ih (l ++ p ++ [old c]) (d 0) (fun i => d (i+1)) (hd 0) (fun _ => hd _)
      (by simpa only [List.append_assoc,List.cons_append,List.nil_append,fill] using hn)
    rw [List.length_append] at hb
    rw [List.length_cons, Nat.add_mul, one_mul]
    simp only [fill,List.length_append,List.length_cons]
    omega

theorem Acts.vanish (a : Acts F R u b) {N L : ℕ} (hr : Kills.{u} R N)
    (hz : ∀ p q w, Plain w → L ≤ List.length w → F (p ++ w ++ q) = 0)
    (w : List (Layer α)) (hw : N*L ≤ w.length) : F w = 0 := by
  suffices ∀ r, ∀ t : List (Layer α), degree t = r → N*L ≤ t.length → F t = 0 from
    this (degree w) w rfl hw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t ht hlen
    have hg : Graded (mask F (N*L) k) R := a.graded (fun v hv hlt => ih _ hlt v rfl hv)
    by_contra hn
    have hc : degree t < N := hg.old_bound hr t (by simpa [mask,hlen,ht] using hn)
    obtain ⟨p,d,v,hp,hd,hl,he⟩ := decorate t
    have hs := gap_bound hz [] p d v hp hd (by rw [he] at hn; exact hn)
    rw [← he] at hs
    exact (not_lt_of_ge hlen) (lt_of_lt_of_le hs (Nat.mul_le_mul_right L (by omega)))

theorem kills_extend [DecidableEq α] {N : ℕ} {l : List α} (hr : Kills.{u} R N) (hN : 1 ≤ N)
    (hl : ∀ c, c ∈ l) (hub : u ≠ b) : Kills.{u} (extend R l u b) (N*(4*N-1)) := by
  intro B _ H h
  have a := acts_of_extend hl hub h
  exact a.vanish hr (a.plain_vanish hr hN)

end Quadratic.Layer

/-! Counts and ordering of the simultaneous integral presentations. -/
namespace Quadratic
variable {α β : Type} {n : ℕ}

def pairs (R : List (Rule α)) : List (α × α) := R.flatMap Rule.terms

def Sparse (R : List (Rule α)) : Prop := ∀ r ∈ R, r.tail.length ≤ 2

def threshold (n : ℕ) := n*n/4 + 1

def Desc (R : List (Rule (Fin n))) : Prop :=
  ∀ i j, (pairs R).count (i,j) = if j ≤ i then 1 else 0

lemma Kills.transport {R : List (Rule α)} {N : ℕ} (hr : Kills.{u} R N)
    {f : α → β} (hf : Function.Surjective f) : Kills.{u} (R.map (Rule.rename f)) N := by
  intro B _ F h w hw
  obtain ⟨s,rfl⟩ : ∃ s : List α, s.map f = w := by
    clear hw
    induction w with
    | nil => exact ⟨[], rfl⟩
    | cons c w ih =>
      obtain ⟨z,rfl⟩ := hf c
      obtain ⟨t,rfl⟩ := ih
      exact ⟨z::t,rfl⟩
  exact hr _ (h.rename (fun r h => List.mem_map.mpr ⟨r,h,rfl⟩)) s (by simpa using hw)

lemma Sparse.rename {R : List (Rule α)} (hs : Sparse R) (f : α → β) :
    Sparse (R.map (Rule.rename f)) := by
  intro s hs'
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs'
  simpa [Rule.rename] using hs r hr

lemma pairs_rename (R : List (Rule α)) (f : α → β) :
    pairs (R.map (Rule.rename f)) = (pairs R).map (Prod.map f f) := by
  simp only [pairs,List.flatMap_map,List.map_flatMap]
  rfl

lemma count_rename [DecidableEq α] [DecidableEq β] (R : List (Rule α)) {f : α → β}
    (hf : Function.Injective f) (i j : α) :
    (pairs (R.map (Rule.rename f))).count (f i, f j) = (pairs R).count (i,j) := by
  have h : Function.Injective (Prod.map f f) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    simp only [Prod.map_apply,Prod.mk.injEq] at he ⊢
    exact ⟨hf he.1,hf he.2⟩
  rw [pairs_rename]
  exact List.count_map_of_injective _ _ h (i,j)

namespace Layer

def idx : Layer (Fin n) → Fin (n+2)
  | Y => 0
  | X => Fin.last (n+1)
  | old c => c.castSucc.succ

lemma idx_surj : Function.Surjective (idx (n := n)) := by
  intro k
  refine Fin.cases ⟨Y,rfl⟩ ?_ k
  intro i
  refine Fin.lastCases ⟨X,rfl⟩ ?_ i
  intro j
  exact ⟨old j,rfl⟩

lemma idx_inj : Function.Injective (idx (n := n)) := by
  intro i j e
  have h := congrArg Fin.val e
  cases i <;> cases j <;> simp [idx] at h ⊢ <;> omega

variable [DecidableEq α]

def freshCount (u b : α) (l : List α) : Layer α × Layer α → ℕ
  | (old c,Y) | (X, old c) => l.count c
  | (X,X) => l.count u
  | (Y,Y) => l.count b
  | _ => 0

lemma count_cross {u b : α} (hub : u ≠ b) (l : List α) (z : Layer α × Layer α) :
    (pairs (l.map (cross u b))).count z = freshCount u b l z := by
  induction l with
  | nil =>
    rcases z with ⟨i,j⟩
    cases i <;> cases j <;> simp [pairs,freshCount]
  | cons c l ih =>
    rw [List.map_cons]
    change List.count z ((cross u b c).terms ++ pairs (l.map (cross u b))) = _
    rw [List.count_append,ih]
    rcases z with ⟨i,j⟩
    by_cases h : c = u
    · subst c
      cases i <;> cases j <;>
        simp [cross,Rule.terms,freshCount,List.count_cons,hub,add_comm]
    by_cases h' : c = b
    · subst c
      cases i <;> cases j <;>
        simp [cross,Rule.terms,freshCount,List.count_cons,h,add_comm]
    cases i <;> cases j <;>
      simp [cross,Rule.terms,freshCount,List.count_cons,h,h',add_comm]

def inheritedCount (R : List (Rule α)) : Layer α × Layer α → ℕ
  | (old i,old j) => (pairs R).count (i,j)
  | _ => 0

lemma count_old (R : List (Rule α)) (i j : Layer α) :
    (pairs (R.map (Rule.rename old))).count (i,j) = inheritedCount R (i,j) := by
  cases i <;> cases j
  case old.old => exact count_rename _ (fun _ _ => old.inj) _ _
  all_goals
    rw [pairs_rename]
    apply List.count_eq_zero.mpr
    simp

def liftRules (R : List (Rule (Fin n))) (u b : Fin n) :=
  (extend R (List.finRange n) u b).map (Rule.rename idx)

lemma desc_extension {R : List (Rule (Fin n))} (hd : Desc R) {u b : Fin n} (hub : u ≠ b) :
    Desc (liftRules R u b) := by
  intro a c
  obtain ⟨i,rfl⟩ := idx_surj a
  obtain ⟨j,rfl⟩ := idx_surj c
  rw [liftRules, count_rename _ idx_inj]
  unfold extend
  have he : ∀ (s t : List (Rule (Layer (Fin n)))), pairs (s ++ t) = pairs s ++ pairs t :=
    fun _ _ => List.flatMap_append
  rw [he,List.count_append,count_old]
  have hc : ∀ (l : List (Rule (Layer (Fin n)))), pairs (⟨(X,Y), []⟩ :: l) = (X,Y) :: pairs l :=
    fun _ => rfl
  rw [hc,List.count_cons,count_cross hub]
  have hl (k : Fin n) : (List.finRange n).count k = 1 :=
    List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange k)
  unfold Desc at hd
  cases i <;> cases j <;> simp [freshCount,inheritedCount,hl,idx,hd,Fin.le_last]

lemma sparse_extension {R : List (Rule (Fin n))} (hs : Sparse R) (u b : Fin n) :
    Sparse (liftRules R u b) := by
  apply Sparse.rename
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · exact hs.rename old r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · simp
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  unfold cross
  split_ifs <;> simp

end Layer

lemma threshold_step (n : ℕ) : threshold (n+2) = threshold n + (n+1) := by
  unfold threshold
  rw [show (n+2)*(n+2) = n*n + 4*n + 4 by ring]
  omega

def One.idx : One → Fin 1 | .u => 0
def Two.idx : Two → Fin 2 | .u => 0 | .b => 1
def Three.idx : Three → Fin 3 | .u => 0 | .x => 1 | .y => 2

theorem construction (n : ℕ) (hn : 1 ≤ n) :
    ∃ (R : List (Rule (Fin n))) (N : ℕ), 1 ≤ N ∧ Kills.{u} R N ∧
      R.length = threshold n ∧ Sparse R ∧ Desc R := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      have h : Function.Surjective One.idx := by
        intro i; fin_cases i; exact ⟨.u,rfl⟩
      refine ⟨_,2,by decide,One.kills.transport h,rfl,?_,?_⟩
      · intro r hr; simp [One.rules,Rule.rename] at hr; subst r; simp
      · intro i j; fin_cases i; fin_cases j; decide
    | 2 =>
      have h : Function.Surjective Two.idx := by
        intro i; fin_cases i
        · exact ⟨.u,rfl⟩
        · exact ⟨.b,rfl⟩
      refine ⟨_,4,by decide,Two.kills.transport h,rfl,?_,?_⟩
      · intro r hr; simp [Two.rules,Rule.rename] at hr
        rcases hr with rfl|rfl <;> simp
      · intro i j; fin_cases i <;> fin_cases j <;> decide
    | 3 =>
      have h : Function.Surjective Three.idx := by
        intro i; fin_cases i
        · exact ⟨.u,rfl⟩
        · exact ⟨.x,rfl⟩
        · exact ⟨.y,rfl⟩
      refine ⟨_,11,by decide,Three.kills.transport h,rfl,?_,?_⟩
      · intro r hr; simp [Three.rules,Rule.rename] at hr
        rcases hr with rfl|rfl|rfl <;> simp
      · intro i j; fin_cases i <;> fin_cases j <;> decide
    | m+4 =>
      obtain ⟨R,N,hN,hk,hl,hs,hd⟩ := ih (m+2) (by omega) (by omega)
      let u : Fin (m+2) := ⟨0,by omega⟩
      let b : Fin (m+2) := ⟨1,by omega⟩
      have hub : u ≠ b := by intro e; have := congrArg Fin.val e; simp [u,b] at this
      refine ⟨Layer.liftRules R u b, N*(4*N-1), Nat.mul_pos hN (by omega),
        Kills.transport (Layer.kills_extend hk hN List.mem_finRange hub) Layer.idx_surj,
        ?_, Layer.sparse_extension hs u b, Layer.desc_extension hd hub⟩
      change _ = threshold (m+2+2)
      rw [threshold_step (m+2)]
      simp [Layer.liftRules,Layer.extend,hl]

end Quadratic

/-! Splitting the signed rules and adjoining monomials. -/
namespace Quadratic
open Finset
variable {α : Type} {n d : ℕ}

def triangle (n : ℕ) : Finset (Fin n × Fin n) := univ.filter fun x => x.2 ≤ x.1

lemma triangle_card (n : ℕ) : (triangle n).card = n*(n+1)/2 := by
  have h (i : Fin n) : (∑ j : Fin n, if j ≤ i then 1 else 0) = (i : ℕ) + 1 := by
    rw [← Finset.card_filter]
    convert Fin.card_Iic i using 2
    ext j
    simp
  rw [triangle, Finset.card_filter, Fintype.sum_prod_type]
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1)]
  have e := Finset.sum_range_id (n+1)
  rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.mul_comm (n+1), add_zero] at e
  exact e

lemma Desc.nodup {R : List (Rule (Fin n))} (hR : Desc R) : (pairs R).Nodup := by
  rw [List.nodup_iff_count_le_one]
  rintro ⟨i,j⟩
  rw [hR i j]
  split <;> omega

lemma Desc.size {R : List (Rule (Fin n))} (hR : Desc R) :
    (pairs R).length = n*(n+1)/2 := by
  have he : (pairs R).toFinset = triangle n := by
    ext ⟨i,j⟩
    simp [triangle, ← List.count_pos_iff,hR i j]
    split <;> simp_all
  rw [← List.toFinset_card_of_nodup hR.nodup,he,triangle_card]

lemma length_le_pairs (R : List (Rule α)) : R.length ≤ (pairs R).length := by
  induction R with
  | nil => exact le_rfl
  | cons r R ih =>
    change (r :: R).length ≤ (r.head :: (r.tail ++ pairs R)).length
    simp only [List.length_cons,List.length_append]
    omega

def Refines (S R : List (Rule α)) : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (F : List α → A), Satisfies S F → Satisfies R F

lemma split {R : List (Rule α)} (hs : Sparse R) (h : R.length < (pairs R).length) :
    ∃ S, S.length = R.length + 1 ∧ pairs S = pairs R ∧ Sparse S ∧ Refines.{u} S R := by
  induction R with
  | nil => simp [pairs] at h
  | cons r R ih =>
    have ht : Sparse R := fun t h => hs t (List.mem_cons_of_mem _ h)
    obtain ⟨z,tail⟩ := r
    cases tail using List.reverseRecOn with
    | nil =>
      change (R.length+1) < (pairs R).length+1 at h
      obtain ⟨S,hS,hp,hsp,href⟩ := ih ht (by omega)
      refine ⟨⟨z,[]⟩ :: S, by simp [hS], ?_, ?_, ?_⟩
      · change z :: pairs S = z :: pairs R
        rw [hp]
      · intro s h
        rcases List.mem_cons.mp h with rfl | h
        · simp
        · exact hsp s h
      · intro A _ F hF s hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hF _ (.head _)
        · exact href F (fun t ht => hF t (.tail _ ht)) s hr
    | append_singleton l x =>
      refine ⟨⟨z,l⟩ :: ⟨x,[]⟩ :: R, rfl, ?_, ?_, ?_⟩
      · simp [pairs,Rule.terms,List.append_assoc]
      · have hl := hs ⟨z,l++[x]⟩ (.head _)
        simp only [List.length_append,List.length_cons,List.length_nil] at hl
        intro t h
        simp only [List.mem_cons] at h
        rcases h with rfl|rfl|h
        · exact Nat.le_of_succ_le hl
        · exact Nat.zero_le _
        · exact ht _ h
      · intro A _ F hF t ht p q
        rcases List.mem_cons.mp ht with rfl|ht
        · have hx : At F p q x = 0 := by
            simpa only [List.map_nil,List.sum_nil] using hF ⟨x,[]⟩ (.tail _ (.head _)) p q
          have hz := hF ⟨z,l⟩ (.head _) p q
          simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
            List.sum_nil,hx,add_zero]
          exact hz
        · exact hF t (.tail _ (.tail _ ht)) p q

theorem prescribed {n d : ℕ} (hn : 1 ≤ n) (hd : threshold n ≤ d) (hu : d ≤ n*n) :
    ∃ (R : List (Rule (Fin n))) (N : ℕ), Kills.{u} R N ∧ R.length = d ∧ Sparse R ∧
      (pairs R).Nodup ∧ (pairs R).length = max d (n*(n+1)/2) := by
  induction d, hd using Nat.le_induction with
  | base =>
    obtain ⟨R,N,_,hk,hl,hs,hr⟩ := construction.{u} n hn
    have := length_le_pairs R
    exact ⟨R,N,hk,hl,hs,hr.nodup,by rw [← hr.size,← hl,max_eq_right this]⟩
  | succ d _ ih =>
    obtain ⟨R,N,hk,hl,hs,hp,hsize⟩ := ih (by omega)
    by_cases h : R.length < (pairs R).length
    · obtain ⟨S,hS,hps,hss,href⟩ := split.{u} hs h
      refine ⟨S,N,?_,hS.trans (by rw [hl]),hss,hps.symm ▸ hp,by rw [hps]; omega⟩
      exact fun F h => hk F (href F h)
    · have hlt : (pairs R).toFinset.card < (univ : Finset (Fin n × Fin n)).card := by
        rw [List.toFinset_card_of_nodup hp]
        simp
        omega
      obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [List.mem_toFinset] at hz
      refine ⟨⟨z,[]⟩::R,N,?_,by simp [hl],?_,List.nodup_cons.mpr ⟨hz,hp⟩,?_⟩
      · exact fun F h => hk F (fun t ht => h t (.tail _ ht))
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact Nat.zero_le _
        · exact hs _ ht
      · change (pairs R).length + 1 = _
        omega

end Quadratic

/-!
Word coordinates on the free associative algebra. We work with mathlib's
actual algebra quotient by the generated two-sided ideal; linear responses
are not an alternative definition of the quotient.
-/
namespace Quadratic
open Module
variable {K : Type u} {α ι : Type} [Field K]

def wordBasis (K : Type u) (α : Type) [Field K] : Basis (List α) K (FreeAlgebra K α) :=
  (FreeAlgebra.basisFreeMonoid K α).reindex FreeMonoid.toList

abbrev word (K : Type u) [Field K] (w : List α) := wordBasis K α w

abbrev coeff (f : FreeAlgebra K α) := (wordBasis K α).repr f

theorem word_eq (K : Type u) [Field K] (w : List α) :
    word K w = (w.map (FreeAlgebra.ι K)).prod := by
  rw [word,wordBasis,Basis.reindex_apply,FreeAlgebra.basisFreeMonoid,Basis.map_apply]
  change MonoidAlgebra.lift K (FreeAlgebra K α) (FreeMonoid α) (FreeMonoid.lift (FreeAlgebra.ι K))
    (MonoidAlgebra.of K (FreeMonoid α) (FreeMonoid.ofList w)) = _
  rw [MonoidAlgebra.lift_of, FreeMonoid.lift_ofList]

theorem word_append (K : Type u) [Field K] (w t : List α) :
    word K (w ++ t) = word K w * word K t := by
  simp [word_eq]

@[simp] theorem coeff_word (K : Type u) [Field K] (w : List α) :
    coeff (word K w) = Finsupp.single w 1 := (wordBasis K α).repr_self w

theorem expansion (f : FreeAlgebra K α) :
    (∑ w ∈ (coeff f).support, coeff f w • word K w) = f := by
  exact (wordBasis K α).linearCombination_repr f

/-- The usual quotient by the two-sided ideal generated by the relations. -/
abbrev AlgebraOf (f : ι → FreeAlgebra K α) :=
  FreeAlgebra K α ⧸ (TwoSidedIdeal.span (Set.range f)).asIdeal

def proj (f : ι → FreeAlgebra K α) : FreeAlgebra K α →ₐ[K] AlgebraOf f :=
  Ideal.Quotient.mkₐ K (TwoSidedIdeal.span (Set.range f)).asIdeal

lemma proj_relation (f : ι → FreeAlgebra K α) (i : ι) : proj f (f i) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span (Set.mem_range_self i))

/-- Every word with a nonzero coefficient has degree m. -/
def Degree (m : ℕ) (f : FreeAlgebra K α) : Prop :=
  ∀ w ∈ (coeff f).support, w.length = m

/-- All terms have degree at least two. -/
def Proper (f : FreeAlgebra K α) : Prop :=
  ∀ w ∈ (coeff f).support, 2 ≤ w.length

/-- Count a monomial once per relation in which its coefficient is nonzero. -/
def weight [Fintype ι] (f : ι → FreeAlgebra K α) : ℕ :=
  ∑ i, (coeff (f i)).support.card

lemma finite_short (α : Type) [Finite α] (N : ℕ) :
    Set.Finite {w : List α | w.length < N} := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h : (⋃ c : α, (List.cons c) '' {w : List α | w.length < n}).Finite :=
      Set.finite_iUnion fun c => ih.image (List.cons c)
    apply (h.insert []).subset
    rintro (_|⟨c,w⟩) hw
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _
        (Set.mem_iUnion.mpr ⟨c,w,by simpa using hw,rfl⟩)

lemma finite_of_vanish [Finite α] {f : ι → FreeAlgebra K α} {N : ℕ}
    (h : ∀ w, N ≤ List.length w → proj f (word K w) = 0) :
    FiniteDimensional K (AlgebraOf f) := by
  let S := (fun w => proj f (word K w)) '' {w : List α | w.length < N}
  have hS : S.Finite := (finite_short α N).image _
  have htop : Submodule.span K S = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (TwoSidedIdeal.span (Set.range f)).asIdeal y
    change proj f x ∈ _
    rw [← expansion x,map_sum]
    apply Submodule.sum_mem
    intro w _
    rw [map_smul]
    apply Submodule.smul_mem
    by_cases hw : w.length < N
    · exact Submodule.subset_span ⟨w, hw, rfl⟩
    · rw [h w (le_of_not_gt hw)]
      exact Submodule.zero_mem _
  exact ⟨Submodule.fg_def.mpr ⟨S,hS,htop⟩⟩

def Complies (f : ι → FreeAlgebra K α) (F : List α → K) : Prop :=
  ∀ i p q, (∑ w ∈ (coeff (f i)).support, coeff (f i) w * F (p ++ w ++ q)) = 0

def responses (f : ι → FreeAlgebra K α) : Submodule K (List α → K) where
  carrier := {F | Complies f F}
  zero_mem' := by intro i p q; simp
  add_mem' := by
    intro F G hF hG i p q
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib,hF i p q,hG i p q,add_zero]
  smul_mem' := by
    intro c F hF i p q
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,hF i p q,mul_zero]

lemma Complies.with_words {f : ι → FreeAlgebra K α} {F : List α → K}
    (h : Complies f F) (i : ι) (p q : List α) :
    (wordBasis K α).constr K F (word K p * f i * word K q) = 0 := by
  rw [← expansion (f i), Finset.mul_sum, Finset.sum_mul, map_sum]
  simpa only [mul_smul_comm,smul_mul_assoc,map_smul,← word_append,word,Basis.constr_basis,
    smul_eq_mul] using h i p q

lemma Complies.with_all {f : ι → FreeAlgebra K α} {F : List α → K}
    (h : Complies f F) (i : ι) (a b : FreeAlgebra K α) :
    (wordBasis K α).constr K F (a * f i * b) = 0 := by
  rw [← expansion a, ← expansion b, Finset.sum_mul, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro p _
  rw [Finset.mul_sum,map_sum]
  apply Finset.sum_eq_zero
  intro q _
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,map_smul,map_smul,h.with_words]
  simp

lemma Complies.ideal {f : ι → FreeAlgebra K α} {F : List α → K} (h : Complies f F)
    {x : FreeAlgebra K α} (hx : x ∈ TwoSidedIdeal.span (Set.range f)) :
    ∀ a b, (wordBasis K α).constr K F (a * x * b) = 0 := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact h.with_all i
  | zero => intros; simp
  | add x y _ _ ih jh =>
    intro a b
    rw [mul_add,add_mul,map_add,ih,jh,add_zero]
  | neg x _ ih =>
    intro a b
    rw [mul_neg,neg_mul,map_neg,ih,neg_zero]
  | left_absorb l x _ ih =>
    intro a b
    rw [← mul_assoc]
    exact ih _ _
  | right_absorb r x _ ih =>
    intro a b
    rw [← mul_assoc, mul_assoc (a*x)]
    exact ih _ _

def toWords (f : ι → FreeAlgebra K α) :
    Dual K (AlgebraOf f) →ₗ[K] (List α → K) where
  toFun L w := L (proj f (word K w))
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma responses_le (f : ι → FreeAlgebra K α) :
    responses f ≤ LinearMap.range (toWords f) := by
  intro F hF
  change Complies f F at hF
  let I := (TwoSidedIdeal.span (Set.range f)).asIdeal.restrictScalars K
  let L := (wordBasis K α).constr K F
  have h : I ≤ LinearMap.ker L := by
    intro x hx
    change x ∈ (TwoSidedIdeal.span (Set.range f)).asIdeal at hx
    change L x = 0
    simpa [L] using hF.ideal (TwoSidedIdeal.mem_asIdeal.mp hx) 1 1
  refine ⟨I.liftQ L h, ?_⟩
  funext w
  change I.liftQ L h (Submodule.Quotient.mk (word K w)) = F w
  rw [Submodule.liftQ_apply]
  exact Basis.constr_basis _ _ _ _

theorem responses_finite {f : ι → FreeAlgebra K α} (h : FiniteDimensional K (AlgebraOf f)) :
    FiniteDimensional K (responses f) :=
  FiniteDimensional.of_injective (Submodule.inclusion (responses_le f))
    (Submodule.inclusion_injective _)

end Quadratic

/-!
A filtered first-letter proof of the Golod–Shafarevich numerical obstruction.
No homogeneity assumption is used for this direction.  All sums over words
are sums over the actual monomial support of a relation.
-/
namespace Quadratic.GS
open Module
variable {K : Type u} {α ι : Type} [Field K] {f : ι → FreeAlgebra K α} {j : ℕ}

/-- Responses supported in degrees strictly less than j. -/
def V (f : ι → FreeAlgebra K α) (j : ℕ) : Submodule K (List α → K) where
  carrier := {F | Complies f F ∧ ∀ w, j ≤ List.length w → F w = 0}
  zero_mem' := ⟨(responses f).zero_mem, fun _ _ => rfl⟩
  add_mem' := fun {x y} hx hy =>
    ⟨(responses f).add_mem hx.1 hy.1, fun w hw => by simp [hx.2 w hw,hy.2 w hw]⟩
  smul_mem' := fun c x hx =>
    ⟨(responses f).smul_mem c hx.1, fun w hw => by simp [hx.2 w hw]⟩

lemma V_le (f : ι → FreeAlgebra K α) (j : ℕ) : V f j ≤ responses f :=
  fun _ h => h.1

lemma V_zero (f : ι → FreeAlgebra K α) : V f 0 = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  exact funext fun w => hx.2 w (Nat.zero_le _)

lemma V_finite (hf : FiniteDimensional K (responses f)) (j : ℕ) :
    FiniteDimensional K (V f j) :=
  FiniteDimensional.of_injective (Submodule.inclusion (V_le f j))
    (Submodule.inclusion_injective _)

abbrev Data (f : ι → FreeAlgebra K α) (j : ℕ) := K × (α → V f j)

/-- Assemble a response by splitting off its empty word and first letter. -/
def glue (f : ι → FreeAlgebra K α) (j : ℕ) : Data f j →ₗ[K] (List α → K) where
  toFun t
    | [] => t.1
    | c::w => (t.2 c).val w
  map_add' a b := by funext w; cases w <;> rfl
  map_smul' c t := by funext w; cases w <;> rfl

lemma glue_inj (f : ι → FreeAlgebra K α) (j : ℕ) : Function.Injective (glue f j) := by
  intro t s he
  apply Prod.ext (congrFun he [])
  funext c
  apply Subtype.ext
  exact funext fun w => congrFun he (c::w)

/-- Residue of the relation at the leftmost position. -/
def res (t : Data f j) (i : ι) (q : List α) :=
  ∑ w ∈ (coeff (f i)).support, coeff (f i) w * glue f j t (w ++ q)

lemma res_mem (hp : ∀ i, Proper (f i)) (t : Data f j) (i : ι) :
    res t i ∈ V f (j-1) := by
  constructor
  · intro k p q
    unfold res
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero ?_
    rintro (_|⟨c,w⟩) hw
    · have := hp i [] hw
      simp at this
    · have hh := (t.2 c).property.1 k (w ++ p) q
      rw [← mul_zero (coeff (f i) (c::w)), ← hh, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro v hv
      change _ * (_ * (t.2 c).val (w ++ (p ++ v ++ q))) = _
      rw [mul_left_comm]
      simp only [List.append_assoc]
  · intro q hq
    unfold res
    apply Finset.sum_eq_zero
    rintro (_|⟨c,w⟩) hw
    · have := hp i [] hw
      simp at this
    · have he := hp i (c::w) hw
      change _ * (t.2 c).val (w ++ q) = _
      rw [(t.2 c).property.2 (w ++ q) (by simp only [List.length_cons,List.length_append] at *; omega),
          mul_zero]

def check (hp : ∀ i, Proper (f i)) (j : ℕ) : Data f j →ₗ[K] (ι → V f (j-1)) where
  toFun t i := ⟨res t i,res_mem hp t i⟩
  map_add' a b := by
    funext i
    apply Subtype.ext
    funext q
    change res (a+b) i q = res a i q + res b i q
    simp [res,mul_add,Finset.sum_add_distrib]
  map_smul' c t := by
    funext i
    apply Subtype.ext
    funext q
    change res (c • t) i q = c * res t i q
    simp [res,Finset.mul_sum,mul_left_comm _ c]

lemma glue_mem (hp : ∀ i, Proper (f i)) {t : Data f j} (ht : t ∈ LinearMap.ker (check hp j)) :
    glue f j t ∈ V f (j+1) := by
  constructor
  · intro i p q
    cases p with
    | nil =>
      have e := congrFun (LinearMap.mem_ker.mp ht) i
      exact congrFun (congrArg Subtype.val e) q
    | cons c v => exact (t.2 c).property.1 i v q
  · intro w hw
    cases w with
    | nil => simp at hw
    | cons c w => exact (t.2 c).property.2 w (by simpa using hw)

def recover (hp : ∀ i, Proper (f i)) (j : ℕ) :
    LinearMap.ker (check hp j) →ₗ[K] V f (j+1) :=
  ((glue f j).domRestrict (LinearMap.ker (check hp j))).codRestrict
    (V f (j+1)) (fun t => glue_mem hp t.property)

lemma recover_inj (hp : ∀ i, Proper (f i)) (j : ℕ) : Function.Injective (recover hp j) := by
  intro t s he
  exact Subtype.ext (glue_inj f j (congrArg Subtype.val he))

def D (f : ι → FreeAlgebra K α) (j : ℕ) := finrank K (V f j)

lemma recurrence [Fintype α] [Fintype ι] (hf : FiniteDimensional K (responses f))
    (hp : ∀ i, Proper (f i)) (j : ℕ) :
    1 + Fintype.card α * D f j ≤ D f (j+1) + Fintype.card ι * D f (j-1) := by
  let _ : ∀ k, FiniteDimensional K (V f k) := V_finite hf
  have hk := LinearMap.finrank_le_finrank_of_injective (recover_inj hp j)
  have hi := (check hp j).range.finrank_le
  have he := (check hp j).finrank_range_add_finrank_ker
  rw [show finrank K (Data f j) = 1 + Fintype.card α * D f j by
    simp [Data, finrank_prod, finrank_pi_fintype, D]] at he
  rw [show finrank K (ι → V f (j-1)) = Fintype.card ι * D f (j-1) by
    simp [finrank_pi_fintype, D]] at hi
  rw [← he, add_comm]
  exact Nat.add_le_add hk hi

/-- The numerical step, including the one-generator case. -/
lemma unbounded (n d : ℕ) (hn : 1 ≤ n) (hd : 4*d ≤ n*n) (u : ℕ → ℕ)
    (h0 : u 0 = 0) (hr : ∀ j, 1 + n*u j ≤ u (j+1) + d*u (j-1)) : ∀ j, j ≤ u j := by
  have hg : ∀ j, 2 + n*u j ≤ 2*u (j+1) := by
    intro j
    induction j with
    | zero =>
      have he := hr 0
      simp [h0] at he ⊢
      omega
    | succ j ih =>
      have h := hr (j+1)
      rw [Nat.add_sub_cancel] at h
      have h₁ := Nat.mul_le_mul_right (u j) hd
      have h₂ := Nat.mul_le_mul_left n ih
      nlinarith
  intro j
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h := hg j
    by_cases he : n = 1
    · subst n
      have h0' : d = 0 := by omega
      subst d
      have h' := hr j
      simp only [one_mul,zero_mul,add_zero] at h'
      omega
    · have := Nat.mul_le_mul_right (u j) (show 2 ≤ n by omega)
      omega

theorem lower [Fintype α] [Fintype ι] (hn : 1 ≤ Fintype.card α)
    (hp : ∀ i, Proper (f i)) (h : FiniteDimensional K (AlgebraOf f)) :
    Fintype.card α * Fintype.card α < 4 * Fintype.card ι := by
  have hf := responses_finite h
  by_contra! hd
  have grow := unbounded _ _ hn hd (D f) (by rw [D,V_zero,finrank_bot]) (recurrence hf hp)
  let m := finrank K (responses f)
  have hu : D f (m+1) ≤ m := Submodule.finrank_mono (V_le f _)
  exact Nat.not_succ_le_self m ((grow (m+1)).trans hu)

end Quadratic.GS

/-! The missing alternating word obstruction and total support bounds. -/
namespace Quadratic
open Module Finset

variable {K M : Type u} {α ι : Type} [Field K] [AddCommGroup M] [Module K M]
  {f : ι → FreeAlgebra K α} {n : ℕ}

lemma independent_by_coords (v : ι → M) (L : ι → M →ₗ[K] K)
    (diag : ∀ i, L i (v i) = 1) (off : ∀ i j, i ≠ j → L i (v j) = 0) :
    LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s c h i hi
  have he := congrArg (L i) h
  rw [map_sum, map_zero, Finset.sum_eq_single_of_mem i hi, map_smul, diag, smul_eq_mul, mul_one] at he
  · exact he
  · intro j _ hj
    rw [map_smul,off i j (Ne.symm hj),smul_zero]

def alt : ℕ → α → α → List α
  | 0, _, _ => []
  | m+1, a, b => a :: alt m b a

@[simp] lemma alt_length (m : ℕ) (a b : α) : (alt m a b).length = m := by
  induction m generalizing a b with
  | zero => rfl
  | succ m ih => simp [alt,ih]

lemma alt_middle (p q : List α) (m : ℕ) (a b c d : α)
    (he : p ++ [c,d] ++ q = alt m a b) : [c,d] = [a,b] ∨ [c,d] = [b,a] := by
  induction p generalizing a b m with
  | nil =>
    match m with
    | 0 | 1 => simp [alt] at he
    | m+2 =>
      simp only [List.nil_append,List.cons_append,alt,List.cons.injEq] at he
      exact .inl (by rw [he.1,he.2.1])
  | cons z p ih =>
    match m with
    | 0 => simp [alt] at he
    | m+1 =>
      simp only [List.cons_append, alt,List.cons.injEq] at he
      exact (ih m b a he.2).symm

/-- Missing both orders would produce infinitely many independent functionals. -/
theorem covers (hf : FiniteDimensional K (AlgebraOf f))
    (h : ∀ i, Degree 2 (f i)) (a b : α) :
    ∃ i, [a,b] ∈ (coeff (f i)).support ∨ [b,a] ∈ (coeff (f i)).support := by
  classical
  by_contra bad
  let delta : ℕ → List α → K := fun k w => if w = alt k a b then 1 else 0
  have hc (k : ℕ) : Complies f (delta k) := by
    intro i p q
    refine Finset.sum_eq_zero ?_
    intro w hw
    obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp (h i w hw)
    have hn : p ++ [c,d] ++ q ≠ alt k a b := by
      intro e
      apply bad
      refine ⟨i,?_⟩
      rcases alt_middle p q k a b c d e with ht|ht
      · exact .inl (ht ▸ hw)
      · exact .inr (ht ▸ hw)
    simp only [delta,ite_eq_right hn,mul_zero]
  let v : ℕ → responses f := fun k => ⟨delta k,hc k⟩
  let L : ℕ → (responses f →ₗ[K] K) :=
    fun k => (LinearMap.proj (alt k a b)).comp (responses f).subtype
  have li : LinearIndependent K v := by
    apply independent_by_coords v L
    · intro k
      change delta k (alt k a b) = 1
      simp [delta]
    · intro i j hij
      change delta j (alt i a b) = 0
      have hn : alt i a b ≠ alt j a b := fun e => hij (by simpa using congrArg List.length e)
      simp [delta,hn]
  have := responses_finite hf
  have : Finite ℕ := li.finite
  exact not_finite ℕ

theorem weight_ge_triangle [Fintype ι] {g : ι → FreeAlgebra K (Fin n)} (hn : 1 ≤ n)
    (hf : FiniteDimensional K (AlgebraOf g)) (h : ∀ i, Degree 2 (g i)) :
    n*(n+1)/2 ≤ weight g := by
  let z : Fin n := ⟨0,hn⟩
  let sort : List (Fin n) → Fin n × Fin n
    | [a,b] => (max a b, min a b)
    | _ => (z,z)
  let all := univ.biUnion fun i => (coeff (g i)).support
  have hs : triangle n ⊆ all.image sort := by
    rintro ⟨a,b⟩ hmem
    have hba : b ≤ a := (Finset.mem_filter.mp hmem).2
    obtain ⟨i,ht|ht⟩ := covers hf h a b
    · apply Finset.mem_image.mpr
      refine ⟨[a,b],Finset.mem_biUnion.mpr ⟨i,mem_univ _,ht⟩,?_⟩
      exact Prod.ext (max_eq_left hba) (min_eq_right hba)
    · apply Finset.mem_image.mpr
      refine ⟨[b,a],Finset.mem_biUnion.mpr ⟨i,mem_univ _,ht⟩,?_⟩
      exact Prod.ext (max_eq_right hba) (min_eq_left hba)
  rw [← triangle_card]
  exact (Finset.card_le_card hs).trans (Finset.card_image_le.trans Finset.card_biUnion_le)

lemma independent_weight [Fintype ι] (h : LinearIndependent K f) :
    Fintype.card ι ≤ weight f := by
  have hw (i : ι) : 1 ≤ (coeff (f i)).support.card := by
    apply Finset.card_pos.mpr
    apply Finsupp.support_nonempty_iff.mpr
    exact fun he => h.ne_zero i ((wordBasis K α).repr.injective (he.trans (map_zero _).symm))
  simpa [weight] using Finset.sum_le_sum (s := univ) (fun i _ => hw i)

end Quadratic

/-! Evaluation of signed rules in the free algebra, preserving every occurrence. -/
namespace Quadratic
open Module Finset
variable {α : Type} {R : List (Rule α)} {N : ℕ}

def pairWord (z : α × α) := [z.1,z.2]

lemma pairWord_inj : Function.Injective (pairWord (α := α)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [pairWord] using h

variable (K : Type u) [Field K]

def mon (z : α × α) : FreeAlgebra K α := word K (pairWord z)

def poly (r : Rule α) : FreeAlgebra K α :=
  mon K r.head - (r.tail.map (mon K)).sum

def polys (R : List (Rule α)) (i : Fin R.length) := poly K (R.get i)

lemma mon_eq (z : α × α) :
    mon K z = FreeAlgebra.ι K z.1 * FreeAlgebra.ι K z.2 := by
  simp [mon,word_eq,pairWord]

lemma respects_proj (R : List (Rule α)) :
    Satisfies R (fun w => proj (polys K R) (word K w)) := by
  intro r hr p q
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr
  let P := proj (polys K R)
  have e := proj_relation (polys K R) i
  change P (poly K (R.get i)) = 0 at e
  rw [poly, map_sub,sub_eq_zero] at e
  have ctx (z : α × α) :
      At (fun w => proj (polys K R) (word K w)) p q z =
      P (word K p) * P (mon K z) * P (word K q) := by
    change P (word K (p ++ (pairWord z ++ q))) = _
    rw [← List.append_assoc,word_append,word_append,map_mul,map_mul]
    rfl
  simp only [ctx,e,map_list_sum,List.map_map,Function.comp_def]
  rw [List.sum_map_mul_right, List.sum_map_mul_left]

theorem finite_polys [Finite α] (h : Kills.{u} R N) :
    FiniteDimensional K (AlgebraOf (polys K R)) :=
  finite_of_vanish (h _ (respects_proj K R))

variable [DecidableEq α]

lemma coeff_total (w : List α) (l : List (α × α)) (hn : l.Nodup) :
    coeff ((l.map (mon K)).sum) w = if w ∈ l.map pairWord then 1 else 0 := by
  induction l with
  | nil => simp [coeff]
  | cons z l ih =>
    obtain ⟨h1,h2⟩ := List.nodup_cons.mp hn
    have hsingle : coeff (mon K z) w = if pairWord z = w then 1 else 0 := by
      rw [mon, coeff_word, Finsupp.single_apply]
    have e : pairWord z ∉ l.map pairWord := by
      intro he
      obtain ⟨z',hm,he⟩ := List.mem_map.mp he
      exact h1 (pairWord_inj he ▸ hm)
    rw [List.map_cons,List.sum_cons]
    change (wordBasis K α).repr (mon K z + _) w = _
    rw [map_add,Finsupp.add_apply,hsingle,ih h2]
    by_cases h : pairWord z = w
    · subst w
      simp [e]
    · simp only [List.map_cons,List.mem_cons,h,Ne.symm h,false_or,↓reduceIte,zero_add]

lemma coeff_poly (r : Rule α) (h : r.terms.Nodup) (w : List α) :
    coeff (poly K r) w =
      if w = pairWord r.head then 1 else if w ∈ r.tail.map pairWord then -1 else 0 := by
  have hn := List.nodup_cons.mp h
  have e : pairWord r.head ∉ r.tail.map pairWord := by
    intro he
    obtain ⟨z,hm,hz⟩ := List.mem_map.mp he
    exact hn.1 (pairWord_inj hz ▸ hm)
  rw [poly, coeff,map_sub,Finsupp.sub_apply,mon,word,Basis.repr_self,Finsupp.single_apply]
  have he := coeff_total K w _ hn.2
  unfold coeff at he
  rw [he]
  by_cases hw : w = pairWord r.head
  · subst w
    simp [e]
  · by_cases ht : w ∈ r.tail.map pairWord <;> simp [hw,Ne.symm hw,ht]

lemma poly_support (r : Rule α) (h : r.terms.Nodup) :
    (coeff (poly K r)).support = (r.terms.map pairWord).toFinset := by
  ext w
  rw [Finsupp.mem_support_iff,coeff_poly K r h]
  by_cases he : w = pairWord r.head
  · simp [he,Rule.terms]
  · by_cases ht : w ∈ r.tail.map pairWord <;> simp [he,ht,Rule.terms]

lemma poly_card (r : Rule α) (h : r.terms.Nodup) :
    (coeff (poly K r)).support.card = r.terms.length := by
  rw [poly_support K r h,List.toFinset_card_of_nodup (h.map pairWord_inj),List.length_map]

lemma poly_degree (r : Rule α) (h : r.terms.Nodup) : Degree 2 (poly K r) := by
  intro w hw
  rw [poly_support K r h,List.mem_toFinset,List.mem_map] at hw
  obtain ⟨_,_,rfl⟩ := hw
  rfl

def SignedThree (p : FreeAlgebra K α) : Prop :=
  (coeff p).support.card ≤ 3 ∧
  ∀ w ∈ (coeff p).support, coeff p w = 1 ∨ coeff p w = -1

omit [DecidableEq α] in
lemma rule_nodup (hn : (pairs R).Nodup) (i : Fin R.length) :
    (R.get i).terms.Nodup := (List.nodup_flatMap.mp hn).1 _ (List.get_mem R i)

lemma polys_three (hn : (pairs R).Nodup) (hs : Sparse R) (i : Fin R.length) :
    SignedThree K (polys K R i) := by
  have hi := rule_nodup hn i
  unfold SignedThree polys
  rw [poly_card K _ hi]
  constructor
  · exact Nat.succ_le_succ (hs _ (List.get_mem R i))
  · intro w hw
    rw [Finsupp.mem_support_iff,coeff_poly K _ hi] at hw
    rw [coeff_poly K _ hi]
    split_ifs at * <;> simp_all

lemma polys_independent (hn : (pairs R).Nodup) :
    LinearIndependent K (polys K R) := by
  let L : Fin R.length → FreeAlgebra K α →ₗ[K] K :=
    fun i => (wordBasis K α).coord (pairWord (R.get i).head)
  apply independent_by_coords (polys K R) L
  · intro i
    change coeff (poly K (R.get i)) (pairWord (R.get i).head) = 1
    rw [coeff_poly K _ (rule_nodup hn i)]
    simp
  · intro i j hij
    have dis : List.Disjoint (R.get i).terms (R.get j).terms := by
      have hpair := List.pairwise_iff_get.mp (List.nodup_flatMap.mp hn).2
      rcases lt_or_gt_of_ne hij with h|h
      · exact hpair i j h
      · exact List.Disjoint.symm (hpair j i h)
    change coeff (poly K (R.get j)) (pairWord (R.get i).head) = 0
    apply Finsupp.notMem_support_iff.mp
    rw [poly_support K _ (rule_nodup hn j),List.mem_toFinset,List.mem_map]
    rintro ⟨z,hz,e⟩
    exact dis (List.Mem.head _) (pairWord_inj e ▸ hz)

omit [DecidableEq α] in
lemma sum_get (R : List (Rule α)) (g : Rule α → ℕ) :
    (∑ i, g (R.get i)) = (R.map g).sum := by
  rw [← List.sum_ofFn]
  simp

lemma polys_weight (hn : (pairs R).Nodup) :
    weight (polys K R) = (pairs R).length := by
  rw [weight,pairs,List.length_flatMap,← sum_get]
  exact Finset.sum_congr rfl fun i _ => poly_card K _ (rule_nodup hn i)

variable {n d : ℕ}

/-- For the ordered letters 0,…,n−1 the support multiplicity matrix is
one on and below the diagonal and zero above it. -/
def Pattern (f : Fin d → FreeAlgebra K (Fin n)) : Prop :=
  ∀ i j, (univ.filter (fun k => [i,j] ∈ (coeff (f k)).support)).card =
    if j ≤ i then 1 else 0

lemma polys_pattern {S : List (Rule (Fin n))} (h : Desc S) : Pattern K (polys K S) := by
  intro i j
  rw [Finset.card_filter,← h i j,pairs,List.count_flatMap,← sum_get]
  apply Finset.sum_congr rfl
  intro k _
  have hn := rule_nodup h.nodup k
  simp only [polys,poly_support K _ hn,List.mem_toFinset, Function.comp_apply,hn.count]
  have e : [i,j] ∈ (S.get k).terms.map pairWord ↔ (i,j) ∈ (S.get k).terms := by
    rw [List.mem_map]
    exact ⟨fun ⟨z,hz,he⟩ => (show z = (i,j) from pairWord_inj he) ▸ hz,
      fun h => ⟨_,h,rfl⟩⟩
  simp only [e]

end Quadratic

/-! ## Main statements -/
namespace Quadratic

variable {n d : ℕ}

/-- Uniform signed rules for all fields, with actual coefficient support. -/
theorem uniform_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ (r : Fin (n*n/4+1) → Rule (Fin n)) (N : ℕ), ∀ (K : Type u) [Field K],
      let f := fun i => poly K (r i)
      (∀ i, Degree 2 (f i)) ∧ LinearIndependent K f ∧
      FiniteDimensional K (AlgebraOf f) ∧ (∀ i, SignedThree K (f i)) ∧
      Pattern K f ∧ weight f = n*(n+1)/2 ∧
      ∀ w, N ≤ List.length w → proj f (word K w) = 0 := by
  obtain ⟨R,N,_,hk,hl,hs,hd⟩ := construction.{u} n hn
  unfold threshold at hl
  rw [← hl]
  refine ⟨R.get, N, fun K _ => ?_⟩
  exact ⟨fun i => poly_degree K _ (rule_nodup hd.nodup i),polys_independent K hd.nodup,
    finite_polys K hk,polys_three K hd.nodup hs,polys_pattern K hd,
    (polys_weight K hd.nodup).trans hd.size, hk _ (respects_proj K R)⟩

/-- The matching lower bound even for nonhomogeneous relations
whose constant and linear terms vanish. -/
theorem lower_bound {K : Type u} [Field K] (hn : 1 ≤ n)
    {f : Fin d → FreeAlgebra K (Fin n)} (hp : ∀ i, Proper (f i))
    (hf : FiniteDimensional K (AlgebraOf f)) : n*n/4 + 1 ≤ d := by
  have h := GS.lower (by simpa using hn) hp hf
  simp only [Fintype.card_fin] at h
  omega

theorem threshold_quadratic (K : Type u) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {d : ℕ | ∃ f : Fin d → FreeAlgebra K (Fin n),
        (∀ i, Degree 2 (f i)) ∧ FiniteDimensional K (AlgebraOf f)}
      (n*n/4 + 1) := by
  constructor
  · obtain ⟨r,_,h⟩ := uniform_witness.{u} n hn
    exact ⟨fun i => poly K (r i),(h K).1,(h K).2.2.1⟩
  · rintro d ⟨f,hd,hf⟩
    exact lower_bound hn (fun i w hw => (hd i w hw).symm.le) hf

theorem threshold_homogeneous (K : Type u) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {d : ℕ | ∃ f : Fin d → FreeAlgebra K (Fin n),
        (∀ i, ∃ m ≥ 2, Degree m (f i)) ∧ FiniteDimensional K (AlgebraOf f)}
      (n*n/4 + 1) := by
  constructor
  · obtain ⟨f,hd,hf⟩ := (threshold_quadratic K n hn).1
    exact ⟨f,fun i => ⟨2,le_rfl,hd i⟩,hf⟩
  · rintro d ⟨f,hd,hf⟩
    apply lower_bound hn _ hf
    intro i w hw
    obtain ⟨m,hm,h⟩ := hd i
    rw [h w hw]
    exact hm

theorem minimum_weight (K : Type u) [Field K] (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {s : ℕ | ∃ (d : ℕ) (f : Fin d → FreeAlgebra K (Fin n)),
        (∀ i, Degree 2 (f i)) ∧ FiniteDimensional K (AlgebraOf f) ∧ weight f = s}
      (n*(n+1)/2) := by
  constructor
  · obtain ⟨r,_,h⟩ := uniform_witness.{u} n hn
    exact ⟨_,fun i => poly K (r i),(h K).1,(h K).2.2.1,(h K).2.2.2.2.2.1⟩
  · rintro _ ⟨_,f,hd,hf,rfl⟩
    exact weight_ge_triangle hn hf hd

theorem minimum_weight_at_count (K : Type u) [Field K] (n d : ℕ)
    (hn : 1 ≤ n) (hd : n*n/4+1 ≤ d) (hu : d ≤ n*n) :
    IsLeast {s : ℕ | ∃ f : Fin d → FreeAlgebra K (Fin n),
        (∀ i, Degree 2 (f i)) ∧ LinearIndependent K f ∧
        FiniteDimensional K (AlgebraOf f) ∧ weight f = s}
      (max d (n*(n+1)/2)) := by
  constructor
  · obtain ⟨R,N,hk,hl,_,hp,hw⟩ := prescribed.{u} hn hd hu
    subst d
    exact ⟨polys K R,fun i => poly_degree K _ (rule_nodup hp i),polys_independent K hp,
      finite_polys K hk,(polys_weight K hp).trans hw⟩
  · rintro _ ⟨f,hq,hi,hf,rfl⟩
    apply max_le _ (weight_ge_triangle hn hf hq)
    simpa using independent_weight hi

end Quadratic
