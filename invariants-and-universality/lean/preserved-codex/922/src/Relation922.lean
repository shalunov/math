import Uniform922

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922


namespace RealTests
open JPCube.Effective (Ar Fn RealVar)
open Computable
open IU923 (tape_fn tape_surj)
open Encodable (encode)
open TypicalConstantSelection (decodeD decodeD_encode pr_decodeD)

noncomputable section

open Numerical

variable {T : X → Node → Prop} {R : X → Node → Node → Prop}

theorem descent_ar (h : Ar (fun r => T (data r))) :
    Ar (fun r (p : Node × Node) => down (T (data r)) p.1 p.2) := by
  have q : Primrec (fun p : Node × Node => p.1.2.getD p.2.2.length 0) :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  have m := (Primrec.fst.comp (Primrec.snd (α := Node) (β := Node))).pair
    (TypicalConstantSelection.pr_snoc (Primrec.snd.comp Primrec.snd) q)
  exact (h.sub snd).conj (.atom (Primrec.eq.comp m Primrec.fst).computablePred)

theorem comparison (h : Ar (fun r (p : Node × Node) => R (data r) p.1 p.2)) :
    A (fun x (p : Node × Node) => cmp (R x) p.1 p.2) := by
  let L := fun (s : RealVar) (p : Node × Node) => slice s 0 (encode p)
  have hl : Ar L := (ar_slice (Ar.read (Computable.encode (α := Node × Node)))).sub
    ((const 0).pair Computable.id)
  let P := fun s (x : Node × Node) => L s x ∧ ∀ p q, L s (p,q) →
    ∀ u, R (data s) u p → ∃ v, R (data s) v q ∧ L s (u,v)
  have hp : Ar P := by
    unfold P
    apply hl.conj
    apply Ar.all
    apply Ar.all
    apply (hl.sub ((snd.comp fst).pair snd)).imp
    apply Ar.all
    apply (h.sub (snd.pair (snd.comp (fst.comp fst)))).imp
    apply Ar.ex
    exact (h.sub (snd.pair (snd.comp (fst.comp fst)))).conj (hl.sub ((snd.comp fst).pair snd))
  refine ⟨P,hp,fun x i => ?_⟩
  constructor
  · rintro ⟨G,t,f⟩
    obtain ⟨s,b,u⟩ := supplyAll x (fun _ j => G (decodeD j))
    have e : L s = G := by funext p; simp only [L,u,decodeD_encode]
    exact ⟨s,b,by unfold P; rw [e,b]; exact ⟨t,f⟩⟩
  rintro ⟨s,rfl,g⟩
  exact ⟨L s,g⟩

theorem shorter_A (h : Ar (fun r (p : Node × Node) => R (data r) p.1 p.2)) :
    A (fun x (p : Node × Node) => shorter (R x) p.1 p.2) := by
  unfold shorter
  apply A.ex
  exact ((A.ar (p := fun x (p : Node × Node) => R x p.1 p.2) h).sub
    (snd.pair (snd.comp fst))).and ((comparison h).sub ((fst.comp fst).pair snd))

theorem trees {p : X → ℕ → Prop} (h : A p) :
    ∃ R : X → Node → Node → Prop,
      (∀ x i, Acc (R x) (start i) ↔ ¬p x i) ∧
      A (fun x (a : ℕ × ℕ) => cmp (R x) (start a.1) (start a.2)) ∧
      A (fun x (a : ℕ × ℕ) => shorter (R x) (start a.1) (start a.2)) := by
  obtain ⟨T,ht,e⟩ := h.tree
  have b : Computable (fun p : ℕ × ℕ => (start p.1,start p.2)) :=
    (fst.pair (const [])).pair (snd.pair (const []))
  have u := descent_ar ht
  exact ⟨fun x => down (T x),fun x i => (down_iff _ _).trans (not_congr (e _ _).symm),
    (comparison (R := fun x => down (T x)) u).sub b,
    (shorter_A (R := fun x => down (T x)) u).sub b⟩

theorem split_compare {a b : X → ℕ → Prop} (h : A a) (k : A b) :
    ∃ u v, A u ∧ A v ∧ ∀ x i, ¬(a x i ∧ b x i) →
      (a x i → u x i) ∧ (b x i → ¬u x i) ∧ (v x i ↔ ¬u x i) := by
  let P := fun x j => (right j = 0 ∧ a x (left j)) ∨ (right j = 1 ∧ b x (left j))
  have g : A P := ((A.ar (p := fun _ j => right j = 0)
    (.eq pr.to_comp (const 0))).and (h.sub pl.to_comp)).or
      ((A.ar (p := fun _ j => right j = 1) (.eq pr.to_comp (const 1))).and (k.sub pl.to_comp))
  obtain ⟨r,f,d,t⟩ := trees g
  have l (n : ℕ) : Computable (fun j => pair j n) :=
    Primrec₂.natPair.to_comp.comp Computable.id (const n)
  refine ⟨_,_,d.sub ((l 1).pair (l 0)),t.sub ((l 0).pair (l 1)),?_⟩
  intro x i e
  have c : Acc (r x) (start (pair i 0)) ↔ ¬a x i := by simp [f,P,left,right]
  have z : Acc (r x) (start (pair i 1)) ↔ ¬b x i := by simp [f,P,left,right]
  by_cases w : a x i
  · have q := z.mpr fun j => e ⟨w,j⟩
    have m := mt c.mp (not_not.mpr w)
    have s := alternative q (a := start (pair i 0)) (fun j => m (j.acc q))
    exact ⟨fun _ => s.le,fun j => (e ⟨w,j⟩).elim,
      ⟨fun j => (m (j.le.acc q)).elim,fun j => (j s.le).elim⟩⟩
  have u := c.mpr w
  exact ⟨fun j => (w j).elim,fun j q => z.mp (q.acc u) j,
    ⟨fun j q => irref u (j.weak q),alternative u⟩⟩

end
end RealTests
end IU922
