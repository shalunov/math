/-
Finite-oracle universal machine. A program word is a pair (code, parameter).
The interpreter tries pairs (prefix length, time) in numerical order, using
Mathlib's ordinary partial-recursive universal evaluator. It accepts the first
successful computation. No totality predicate enters the interpreter.
-/
import IU42Relative

open Encodable Nat.Partrec
set_option autoImplicit false

namespace IUA42

def pref (y : Tape) (k : ℕ) : List ℕ := (List.range k).map fun i => (y i).toNat

@[simp] theorem pref_len (y : Tape) (k : ℕ) : (pref y k).length = k := by simp [pref]
@[simp] theorem pref_zero (y : Tape) : pref y 0 = [] := rfl

theorem pref_succ (y : Tape) (k : ℕ) :
    pref y (k+1) = pref y k ++ [(y k).toNat] := by simp [pref, List.range_succ]

theorem pref_get (y : Tape) {k i : ℕ} (h : i < k) : (pref y k)[i]? = some (y i).toNat := by
  simp [pref, List.getElem?_range h]

theorem pref_take (y : Tape) {k i : ℕ} (h : i ≤ k) :
    (pref y k).take i = pref y i := by simp [pref, ← List.map_take, List.take_range, min_eq_left h]

theorem pref_rec (y : Tape) : ComputableIn (bits y) (pref y) := by
  apply (ComputableIn.natRec (f := id) (g := fun _ : ℕ => ([] : List ℕ))
    (h := fun _ z => z.2 ++ [(y z.1).toNat]) Primrec.id.computableIn
    (Primrec.const _).computableIn
    (Primrec.list_concat.computableIn₂.comp (Primrec.snd.comp .snd).computableIn
      ((read (red_refl y)).comp (Primrec.fst.comp .snd).computableIn)).to₂).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (· ++ [(y n).toNat]) ih |>.trans (pref_succ y n).symm

def tryAt (e i : ℕ) (L : List ℕ) (t : ℕ) : Option ℕ :=
  Code.evaln t (Denumerable.ofNat Code e.unpair.1) (encode (e.unpair.2,i,L))

theorem tryAt_pr : Primrec fun p : ℕ × ℕ × List ℕ × ℕ => tryAt p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  Code.primrec_evaln.comp (((Primrec.snd.comp (Primrec.snd.comp .snd)).pair
    ((Primrec.ofNat Code).comp (Primrec.fst.comp (Primrec.unpair.comp .fst)))).pair
    (Primrec.encode.comp ((Primrec.snd.comp (Primrec.unpair.comp .fst)).pair
      ((Primrec.fst.comp .snd).pair (Primrec.fst.comp (Primrec.snd.comp .snd))))))

def trial (y : Tape) (e i w : ℕ) : Option ℕ :=
  tryAt e i (pref y w.unpair.1) w.unpair.2

def phi (y : Tape) (e i : ℕ) : Part ℕ := Nat.rfindOpt (trial y e i)

theorem phi_rec (y : Tape) :
    RecursiveIn (bits y) fun p : ℕ × ℕ => phi y p.1 p.2 :=
  by
    refine RecursiveIn.rfindOpt (O := bits y) (f := fun (p : ℕ × ℕ) w => trial y p.1 p.2 w) ?_
    change ComputableIn (bits y) fun q : (ℕ × ℕ) × ℕ =>
      tryAt q.1.1 q.1.2 (pref y q.2.unpair.1) q.2.unpair.2
    have h : ComputableIn (bits y) (fun q : (ℕ × ℕ) × ℕ =>
        (q.1.1,q.1.2,pref y q.2.unpair.1,q.2.unpair.2)) :=
      (Primrec.fst.comp .fst).computableIn.pair
        ((Primrec.snd.comp .fst).computableIn.pair
          (((pref_rec y).comp (Primrec.fst.comp (Primrec.unpair.comp .snd)).computableIn).pair
            (Primrec.snd.comp (Primrec.unpair.comp .snd)).computableIn))
    have hh := tryAt_pr.computableIn.comp h
    exact hh

abbrev Test := ℕ × ℕ × List ℕ → Option ℕ

def Compiles (a : Test) (c : ℕ) : Prop :=
  ∀ y d i v, (∃ w, v ∈ trial y (Nat.pair c d) i w) ↔ ∃ k, a (d,i,pref y k) = some v

theorem compiler {a : Test} (h : Primrec a) : ∃ c, Compiles a c := by
  have h' : Primrec fun n => (decode n).bind a :=
    Primrec.decode.option_bind (h.comp .snd).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h'.to_comp.ofOption)
  refine ⟨encode c, ?_⟩
  intro y d i v
  have ht (k t : ℕ) :
      trial y (Nat.pair (encode c) d) i (Nat.pair k t) =
        Code.evaln t c (encode (d,i,pref y k)) := by
    simp [trial, tryAt, Denumerable.ofNat_encode]
  constructor
  · rintro ⟨w, hw⟩
    rw [← Nat.pair_unpair w, ht] at hw
    have hmem := Code.evaln_complete.mpr ⟨_, hw⟩
    rw [hc] at hmem
    exact ⟨w.unpair.1, by simpa using hmem⟩
  · rintro ⟨k, hk⟩
    have hmem : v ∈ c.eval (encode (d,i,pref y k)) := by rw [hc]; simpa using hk
    obtain ⟨t, ht'⟩ := Code.evaln_complete.mp hmem
    exact ⟨Nat.pair k t, by rw [ht]; exact ht'⟩

theorem Compiles.dom {a : Test} {c : ℕ} (h : Compiles a c) (y : Tape) (d i : ℕ) :
    (phi y (Nat.pair c d) i).Dom ↔ ∃ k v, a (d,i,pref y k) = some v := by
  rw [phi, Nat.rfindOpt_dom]
  exact ⟨fun ⟨w,v,hw⟩ => let ⟨k,hk⟩ := (h y d i v).mp ⟨_,hw⟩; ⟨k,v,hk⟩,
    fun ⟨k,v,hk⟩ => let ⟨w,hw⟩ := (h y d i v).mpr ⟨_,hk⟩; ⟨w,v,hw⟩⟩

theorem Compiles.sound {a : Test} {c : ℕ} (h : Compiles a c) {y : Tape} {d i v : ℕ}
    (hm : v ∈ phi y (Nat.pair c d) i) : ∃ k, a (d,i,pref y k) = some v :=
  (h y d i v).mp (Nat.rfindOpt_spec hm)

theorem Compiles.answer {a : Test} {c : ℕ} (h : Compiles a c) {y : Tape} {d i v : ℕ}
    (hs : ∀ k u, a (d,i,pref y k) = some u → u = v)
    (hc : ∃ k, a (d,i,pref y k) = some v) : v ∈ phi y (Nat.pair c d) i := by
  obtain ⟨k,hk⟩ := hc
  obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp ((h.dom y d i).mpr ⟨k,v,hk⟩)
  obtain ⟨l,hl⟩ := h.sound hu
  exact hs l u hl ▸ hu

open Classical in
noncomputable def J (y : Tape) (k : ℕ) : Bool := decide (phi y k k).Dom

@[simp] theorem J_true (y : Tape) (k : ℕ) : J y k = true ↔ (phi y k k).Dom := by
  simp [J]

end IUA42
