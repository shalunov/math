import IU923Base

/-!
Primitive recursion on the actual prefix codes of §9.2.3.
All tree tests below are syntax terms in `PR`.
-/

namespace IU923

open Nat
open Encodable (encode)
namespace PR

@[simp] theorem run_zero (x : ℕ) : run .zero x = 0 := by rw [run]
@[simp] theorem run_succ (x : ℕ) : run .succ x = x + 1 := by rw [run]
@[simp] theorem run_fst (x : ℕ) : run .fst x = x.unpair.1 := by rw [run]
@[simp] theorem run_snd (x : ℕ) : run .snd x = x.unpair.2 := by rw [run]
@[simp] theorem run_pair (f g : PR) (x : ℕ) :
    run (.pair f g) x = Nat.pair (run f x) (run g x) := by rw [run]
@[simp] theorem run_comp (f g : PR) (x : ℕ) :
    run (.comp f g) x = run f (run g x) := by rw [run]

theorem run_recn_zero (f g : PR) (x : ℕ) :
    run (.recn f g) (Nat.pair x 0) = run f x := by
  simp only [run, unpair_pair]
  rfl

theorem run_recn_succ (f g : PR) (x n : ℕ) :
    run (.recn f g) (Nat.pair x (n+1)) =
      run g (Nat.pair x (Nat.pair n (run (.recn f g) (Nat.pair x n)))) := by
  simp only [run, unpair_pair]

def ident : PR := .pair .fst .snd

@[simp] theorem run_ident (x : ℕ) : run ident x = x := by
  simp [ident]

def const : ℕ → PR
  | 0 => .zero
  | n+1 => .comp .succ (const n)

@[simp] theorem run_const (a x : ℕ) : run (const a) x = a := by
  induction a <;> simp [const, *]

def pred : PR := .comp (.recn .zero (.comp .fst .snd)) (.pair .zero ident)

@[simp] theorem run_pred (x : ℕ) : run pred x = x.pred := by
  cases x <;> simp [pred, run_recn_zero, run_recn_succ]

def iter (f : PR) : PR := .recn ident (.comp f (.comp .snd .snd))

@[simp] theorem run_iter (f : PR) (x n : ℕ) :
    run (iter f) (Nat.pair x n) = (run f)^[n] x := by
  induction n with
  | zero => simp [iter, run_recn_zero]
  | succ n ih =>
    unfold iter at *
    rw [run_recn_succ, Function.iterate_succ_apply']
    simp [ih]

def sub : PR := iter pred

@[simp] theorem run_sub (a b : ℕ) : run sub (Nat.pair a b) = a - b := by
  unfold sub
  rw [run_iter]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', run_pred, ih, Nat.pred_eq_sub_one, Nat.sub_sub]

def ifZero (t f g : PR) : PR := .comp (.recn f (.comp g .fst)) (.pair ident t)

@[simp] theorem run_ifZero (t f g : PR) (x : ℕ) :
    run (ifZero t f g) x = if run t x = 0 then run f x else run g x := by
  simp only [ifZero, run_comp, run_pair, run_ident]
  cases run t x <;> simp [run_recn_zero, run_recn_succ]

/-- Successful tests return zero. -/
def eqTest (f g : PR) : PR :=
  ifZero (.comp sub (.pair f g)) (.comp sub (.pair g f)) .succ

@[simp] theorem run_eqTest (f g : PR) (x : ℕ) :
    run (eqTest f g) x = 0 ↔ run f x = run g x := by
  simp [eqTest, Nat.sub_eq_zero_iff_le]
  split <;> omega

def hd : PR := .comp .fst pred
def tl : PR := .comp .snd pred
def drop : PR := iter tl
def nth : PR := .comp hd drop

theorem run_hd (xs : List ℕ) : run hd (encode xs) = xs.head?.getD 0 := by
  cases xs <;> simp [hd]

theorem run_tl (xs : List ℕ) : run tl (encode xs) = encode xs.tail := by
  cases xs <;> simp [tl]

theorem run_drop (xs : List ℕ) (i : ℕ) :
    run drop (Nat.pair (encode xs) i) = encode (xs.drop i) := by
  unfold drop
  rw [run_iter]
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, run_tl, ih]
    cases xs <;> simp

theorem run_nth (xs : List ℕ) (i : ℕ) :
    run nth (Nat.pair (encode xs) i) = xs[i]?.getD 0 := by
  rw [nth, run_comp, run_drop, run_hd, List.head?_drop]

@[simp] theorem run_nth_pre (x : B) (n i : ℕ) :
    run nth (Nat.pair (pre x n) i) = if i < n then x i else 0 := by
  rw [pre, run_nth, List.getElem?_ofFn]
  split <;> rfl

/-- One step on the state (remaining input, accumulator). Empty input is absorbing. -/
def foldStep (f : PR) : PR :=
  ifZero .fst ident (.pair (.comp tl .fst) (.comp f (.pair .snd (.comp hd .fst))))

theorem run_foldStep_iter (f : PR) (xs : List ℕ) (a k : ℕ) (h : xs.length ≤ k) :
    (run (foldStep f))^[k] (Nat.pair (encode xs) a) =
      Nat.pair 0 (xs.foldl (fun b x => run f (Nat.pair b x)) a) := by
  induction k generalizing xs a with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h)
    simp [this]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have e : run (foldStep f) (Nat.pair (encode ([] : List ℕ)) a) =
          Nat.pair (encode ([] : List ℕ)) a := by simp [foldStep]
      rw [e, ih [] a (Nat.zero_le _)]
    | cons x xs =>
      have e : run (foldStep f) (Nat.pair (encode (x :: xs)) a) =
          Nat.pair (encode xs) (run f (Nat.pair a x)) := by
        simp only [foldStep, run_ifZero, run_fst, Nat.unpair_pair, run_pair, run_comp,
          run_snd, run_hd, run_tl]
        simp
      rw [e, ih xs _ (Nat.le_of_succ_le_succ h), List.foldl_cons]

/-- Fold with step code acting on (accumulator, entry). The input code itself
bounds the number of steps. -/
def foldl (f : PR) : PR := .comp .snd (.comp (iter (foldStep f)) (.pair ident .fst))

theorem run_foldl (f : PR) (xs : List ℕ) (a : ℕ) :
    run (foldl f) (Nat.pair (encode xs) a) = xs.foldl (fun b x => run f (Nat.pair b x)) a := by
  simp only [foldl, run_comp, run_pair, run_fst, run_ident, unpair_pair, run_iter,
    run_foldStep_iter f xs a _ (Encodable.length_le_encode xs), run_snd]

def length : PR := .comp (foldl (.comp .succ .fst)) (.pair ident .zero)

theorem run_length (xs : List ℕ) : run length (encode xs) = xs.length := by
  simp only [length, run_comp, run_pair, run_zero, run_ident, run_foldl, run_fst,
    unpair_pair, run_succ]
  suffices ∀ a : ℕ, xs.foldl (fun b _ => b + 1) a = a + xs.length by simp [this]
  induction xs with
  | nil => simp
  | cons x xs ih => intro a; rw [List.foldl_cons, ih, List.length_cons]; omega

@[simp] theorem run_length_pre (x : B) (n : ℕ) : run length (pre x n) = n := by
  rw [pre, run_length, List.length_ofFn]

def revMap (f : PR) : PR :=
  .comp (foldl (.comp .succ (.pair (.comp f .snd) .fst))) (.pair ident .zero)

theorem run_revMap (f : PR) (xs : List ℕ) :
    run (revMap f) (encode xs) = encode ((xs.map (run f)).reverse) := by
  simp only [revMap, run_comp, run_pair, run_zero, run_ident, run_foldl, run_fst,
    run_snd, unpair_pair, run_succ]
  suffices ∀ ys : List ℕ, xs.foldl (fun b x => Nat.pair (run f x) b + 1) (encode ys) =
      encode ((xs.map (run f)).reverse ++ ys) by simpa using this []
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys
    rw [List.foldl_cons]
    change xs.foldl _ (encode (run f x :: ys)) = _
    rw [ih, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]

def map (f : PR) : PR := .comp (revMap ident) (revMap f)

theorem run_map (f : PR) (xs : List ℕ) :
    run (map f) (encode xs) = encode (xs.map (run f)) := by
  rw [map, run_comp, run_revMap, run_revMap]
  have h : run ident = id := funext run_ident
  simp [h]

@[simp] theorem run_map_pre (f : PR) (x : B) (n : ℕ) :
    run (map f) (pre x n) = pre (run f ∘ x) n := by
  rw [pre, run_map, List.map_ofFn]; rfl

@[simp] theorem pair_zero_iff (a b : ℕ) : Nat.pair a b = 0 ↔ a = 0 ∧ b = 0 :=
  Nat.pair_eq_pair (c := 0) (d := 0)

@[simp] theorem run_pair_eq_zero (f g : PR) (x : ℕ) :
    run (.pair f g) x = 0 ↔ run f x = 0 ∧ run g x = 0 := by
  rw [run_pair]
  exact Nat.pair_eq_pair (c := 0) (d := 0)

def neTest (f g : PR) := ifZero (eqTest f g) .succ .zero

@[simp] theorem run_neTest (f g : PR) (x : ℕ) :
    run (neTest f g) x = 0 ↔ run f x ≠ run g x := by
  simp [neTest]

/-- Read the newest available entry. Empty prefixes impose no condition. -/
def checkRun (t : PR) : PR :=
  let k := comp pred length
  ifZero length .zero (eqTest (.comp nth (.pair ident k)) (.comp t k))

theorem run_checkRun (t : PR) (x : B) (n : ℕ) :
    run (checkRun t) (pre x n) = 0 ↔ (0 < n → x n.pred = run t n.pred) := by
  cases n <;> simp [checkRun]

/-- Inputs are a prefix of each real and a third prefix supplying
a proposed coordinate of disagreement in its first entry. -/
def disagree : PR :=
  let k := comp nth (.pair (.comp .snd .snd) .zero)
  ifZero (.comp sub (.pair (.comp length .fst) k)) .zero
    (neTest (.comp nth (.pair .fst k)) (.comp nth (.pair (.comp .fst .snd) k)))

theorem run_disagree (x y w : B) (n : ℕ) :
    run disagree (Nat.pair (pre x n) (Nat.pair (pre y n) (pre w n))) = 0 ↔
      (w 0 < n → x (w 0) ≠ y (w 0)) := by
  cases n with
  | zero => simp [disagree]
  | succ n =>
    by_cases h : w 0 < n+1
    · simp [disagree, Nat.sub_eq_zero_iff_le, h, Nat.not_le.mpr h]
    · simp [disagree, h, Nat.le_of_not_lt h]

end PR

/-- Pair two reals coordinate by coordinate, preserving prefix lengths. -/
def pairB (x y : B) : B := fun n => Nat.pair (x n) (y n)

@[simp] theorem fst_pairB (x y : B) : run .fst ∘ pairB x y = x := by
  funext i; simp [pairB]

@[simp] theorem snd_pairB (x y : B) : run .snd ∘ pairB x y = y := by
  funext i; simp [pairB]

@[simp] theorem pairB_projections (x : B) :
    pairB (run .fst ∘ x) (run .snd ∘ x) = x := by
  funext i; simp [pairB]

theorem pre_ext {x y : B} (h : ∀ n, pre x n = pre y n) : x = y := by
  funext i
  have e := congrArg (fun c => run .nth (Nat.pair c i)) (h (i+1))
  simpa using e

namespace proj

variable {A D : Type} {c d : A → B} {P R : A → Prop}

theorem congr (h : proj c P) (e : ∀ a, P a ↔ R a) : proj c R := by
  rwa [show R = P from (funext fun a => propext (e a).symm)]

theorem comp (h : proj c P) (f : D → A) : proj (c ∘ f) (P ∘ f) := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun a => ht (f a)⟩

theorem pull (h : proj c P) (f : PR) (hf : ∀ a n, run f (pre (d a) n) = pre (c a) n) :
    proj d P := by
  obtain ⟨t, ht⟩ := h
  refine ⟨.comp t (.pair (.comp f .fst) .snd), fun a => ?_⟩
  simp only [ht a, PR.run_comp, PR.run_pair, PR.run_fst, PR.run_snd, unpair_pair, hf]

theorem map_pre {P : B → Prop} (h : proj id P) (f : PR) :
    proj id (fun x => P (run f ∘ x)) :=
  (h.comp (fun x : B => run f ∘ x)).pull (.map f) (fun x n => PR.run_map_pre f x n)

theorem and (hP : proj c P) (hR : proj c R) : proj c (fun a => P a ∧ R a) := by
  obtain ⟨s, hs⟩ := hP
  obtain ⟨t, ht⟩ := hR
  refine ⟨.pair (.comp s (.pair .fst (.comp (.map .fst) .snd)))
                 (.comp t (.pair .fst (.comp (.map .snd) .snd))), fun a => ?_⟩
  simp only [PR.pair_zero_iff, PR.run_pair, PR.run_comp, PR.run_fst,
    PR.run_snd, unpair_pair, PR.run_map_pre, hs a, ht a]
  constructor
  · rintro ⟨⟨x, hx⟩, y, hy⟩
    refine ⟨pairB x y, fun n => ?_⟩
    rw [fst_pairB, snd_pairB]
    exact ⟨hx n, hy n⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨run .fst ∘ w, fun n => (hw n).1⟩, run .snd ∘ w, fun n => (hw n).2⟩

/-- A projected singleton can be inserted as an additional real parameter
in any prefix test. The new witness packs the parameter, its membership
witness and the original test witness. -/
theorem withParam {z : B} (h : proj id (fun w => w = z)) (c : A → B) (t : PR) :
    proj c (fun a => ∃ v : B, ∀ n,
      run t (Nat.pair (pre (c a) n) (Nat.pair (pre z n) (pre v n))) = 0) := by
  obtain ⟨s, hs⟩ := h
  let y : PR := .comp (.map .fst) .snd
  let tail : PR := .comp (.map .snd) .snd
  let u : PR := .comp (.map .fst) tail
  let v : PR := .comp (.map .snd) tail
  refine ⟨.pair (.comp s (.pair y u)) (.comp t (.pair .fst (.pair y v))), fun a => ?_⟩
  simp only [PR.pair_zero_iff, PR.run_pair, PR.run_comp, PR.run_fst, PR.run_snd,
    unpair_pair, y, u, v, tail, PR.run_map_pre]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨p, hp⟩ := (hs z).mp rfl
    refine ⟨pairB z (pairB p w), fun n => ?_⟩
    rw [fst_pairB, snd_pairB, fst_pairB, snd_pairB]
    exact ⟨hp n, hw n⟩
  · rintro ⟨w, hw⟩
    have e : run .fst ∘ w = z := (hs _).mpr
      ⟨run .fst ∘ (run .snd ∘ w), fun n => (hw n).1⟩
    refine ⟨run .snd ∘ (run .snd ∘ w), fun n => ?_⟩
    simpa only [e] using (hw n).2

end proj

/-- A singleton's complement is projected by guessing the unique member
and a coordinate where the input differs from it. -/
theorem hyp_of_proj_eq {z : B} (h : proj id (fun w => w = z)) : hyp z := by
  refine ⟨h, (h.withParam id .disagree).congr (fun x => ?_)⟩
  simp only [id_eq, PR.run_disagree]
  constructor
  · rintro ⟨w, hw⟩ e
    exact hw (w 0 + 1) (Nat.lt_succ_self _) (congrFun e _)
  · intro ne
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
      by_contra! hn
      exact ne (funext hn)
    exact ⟨fun _ => i, fun _ _ => hi⟩

theorem hyp_run (t : PR) : hyp (run t) := by
  apply hyp_of_proj_eq
  refine ⟨.comp (.checkRun t) .fst, fun x => ?_⟩
  simp only [id_eq, PR.run_comp, PR.run_fst, unpair_pair, PR.run_checkRun]
  constructor
  · rintro rfl
    exact ⟨fun _ => 0, fun _ _ => rfl⟩
  · rintro ⟨_, hw⟩
    exact funext fun n => hw (n+1) (Nat.zero_lt_succ _)

theorem hyp_const (a : ℕ) : hyp (fun _ => a) := by
  rw [show (fun _ : ℕ => a) = run (PR.const a) from (funext (PR.run_const a)).symm]
  exact hyp_run _

theorem hyp_cq_free : hyp (cq (fun _ _ => none)) := hyp_const 0

theorem hyp_pair {x y : B} (hx : hyp x) (hy : hyp y) :
    hyp (fun i => Nat.pair (x i) (y i)) := by
  apply hyp_of_proj_eq
  refine ((hx.1.map_pre .fst).and (hy.1.map_pre .snd)).congr (fun w => ?_)
  change (run .fst ∘ w = x ∧ run .snd ∘ w = y) ↔ w = pairB x y
  constructor
  · rintro ⟨rfl, rfl⟩
    exact (pairB_projections w).symm
  · rintro rfl
    exact ⟨fst_pairB x y, snd_pairB x y⟩

/-- An operation computing every output prefix from the corresponding
input prefix preserves hyp. -/
theorem hyp_of_pre {x y : B} (hx : hyp x) (f : PR)
    (hf : ∀ n, run f (pre x n) = pre y n) : hyp y := by
  apply hyp_of_proj_eq
  refine (hx.1.withParam id (.eqTest .fst (.comp f (.comp .fst .snd)))).congr (fun w => ?_)
  simp only [id_eq, PR.run_eqTest, PR.run_comp, PR.run_fst, PR.run_snd, unpair_pair, hf]
  constructor
  · rintro ⟨_, h⟩
    exact pre_ext h
  · rintro rfl
    exact ⟨fun _ => 0, fun _ => rfl⟩

theorem hyp_map {x : B} (hx : hyp x) (f : PR) : hyp (run f ∘ x) :=
  hyp_of_pre hx (.map f) (PR.run_map_pre f x)

end IU923
