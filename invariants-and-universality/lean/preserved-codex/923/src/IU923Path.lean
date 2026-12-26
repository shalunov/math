import IU923Oracle

/-! The path obtained by choosing the least allowed successor at each
stage is hyperarithmetic when the extension predicate is lightface. -/

namespace IU923

open InvariantsUniversality.JPCube.Effective
open Encodable (encode)

namespace Path

private def initial (z : B) (n : ℕ) := List.ofFn fun i : Fin n => z i

private def LeastSteps (V : List ℕ → Prop) (z : B) : Prop :=
  ∀ n, V (initial z n ++ [z n]) ∧ ∀ k < z n, ¬V (initial z n ++ [k])

private theorem unique {V : List ℕ → Prop} {x y : B}
    (hx : LeastSteps V x) (hy : LeastSteps V y) : x = y := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have e : initial x n = initial y n :=
      congrArg List.ofFn (funext fun i : Fin n => ih i i.isLt)
    have a := hx n
    rw [e] at a
    rcases lt_trichotomy (x n) (y n) with h | h | h
    · exact ((hy n).2 _ h a.1).elim
    · exact h
    · exact (a.2 _ h (hy n).1).elim

private theorem exists_steps {V : List ℕ → Prop} (h0 : V [])
    (hs : ∀ s, V s → ∃ n : ℕ, V (s ++ [n])) : ∃ z : B, LeastSteps V z := by
  classical
  have hnext (s : List ℕ) : ∃ m, V s → V (s ++ [m]) ∧ ∀ k < m, ¬V (s ++ [k]) := by
    by_cases h : V s
    · exact ⟨Nat.find (hs s h), fun _ =>
        ⟨Nat.find_spec (hs s h), fun _ hk => Nat.find_min (hs s h) hk⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose nextDigit step using hnext
  let u := Nat.rec (motive := fun _ => List ℕ) [] (fun _ s => s ++ [nextDigit s])
  let z : B := fun i => nextDigit (u i)
  have hv (n : ℕ) : V (u n) := by
    induction n with
    | zero => exact h0
    | succ n ih => exact (step _ ih).1
  have he (n : ℕ) : initial z n = u n := by
    induction n with
    | zero => exact List.ofFn_zero
    | succ n ih =>
      have h : initial z (n+1) = initial z n ++ [z n] := List.ofFn_succ_last
      rw [h, ih]
  refine ⟨z, fun n => ?_⟩
  rw [he]
  exact step _ (hv n)

/-- One projected predicate certifies both the selected extension and
the failure of every smaller extension. -/
private theorem graph {V : List ℕ → Prop}
    (h : light (fun s : List ℕ => fun _ => encode s) V) :
    proj (fun p : List ℕ × Bool => fun _ => encode p)
      (fun p => if p.2 then V p.1 else ¬V p.1) := by
  let c := fun p : List ℕ × Bool => fun _ : ℕ => encode p
  have hv : light c (fun p => V p.1) :=
    h.comp_recode Prod.fst .fst (by rintro ⟨s, b⟩ i; simp [c, Encodable.encode_prod_val])
  have hb : light c (fun p => p.2 = true) := by
    refine (light.readAt c .zero (.eqTest (.comp .snd .fst) (.const (encode true)))).congr ?_
    rintro ⟨s, b⟩
    cases b <;> simp [c, Encodable.encode_prod_val]
  refine ((hv.1.and hb.1).or (hv.2.and hb.2)).congr ?_
  rintro ⟨s, b⟩
  cases b <;> simp

open Computable in
private theorem certified {R : RealVar → List ℕ × Bool → Prop} (hR : Ar R) :
    Ar (fun r (_ : ℕ) => ∀ n, R r (initial (tape 0 r) n ++ [tape 0 r n], true) ∧
      ∀ k < tape 0 r n, R r (initial (tape 0 r) n ++ [k], false)) := by
  apply Ar.all
  apply Ar.conj
  · exact ((((word_fn (tape_fn 0)).sub snd).map₂ ((tape_fn 0).sub snd) list_concat).pair
      (.lift (const true))).subst hR
  · apply Ar.all
    apply Ar.imp
    · exact ((Fn.lift snd).pair ((tape_fn 0).sub (snd.comp fst))).subst (Ar.lt fst snd)
    · exact ((((word_fn (tape_fn 0)).sub (snd.comp fst)).map₂ (.lift snd) list_concat).pair
        (.lift (const false))).subst hR

end Path

open IU923.Path in
theorem hyp_path {V : List ℕ → Prop}
    (h : light (fun s : List ℕ => fun _ => Encodable.encode s) V)
    (h0 : V []) (hs : ∀ s, V s → ∃ n : ℕ, V (s ++ [n])) :
    ∃ z : B, hyp z ∧ ∀ n, V (List.ofFn fun i : Fin n => z i) := by
  obtain ⟨z, hz⟩ := exists_steps h0 hs
  refine ⟨z, hyp_of_proj_eq ?_, ?_⟩
  · obtain ⟨R, hR, sound, complete⟩ := oracle_of_proj (graph h)
    refine (proj_of_ar (certified hR) (tape_fn 0)).congr (fun y => ?_)
    constructor
    · rintro ⟨r, hr, rfl⟩
      apply unique _ hz
      intro n
      exact ⟨sound r _ (hr n).1, fun k hk => sound r _ ((hr n).2 k hk)⟩
    · intro he
      subst y
      obtain ⟨r, hr, hc⟩ := complete z
      refine ⟨r, fun n => ?_, hr⟩
      rw [hr]
      exact ⟨hc _ (hz n).1, fun k hk => hc _ ((hz n).2 k hk)⟩
  · intro n
    cases n with
    | zero => simpa only [List.ofFn_zero] using h0
    | succ n =>
      rw [List.ofFn_succ_last]
      exact (hz n).1

end IU923
