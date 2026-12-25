import IUGregoryFragmentRecords
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical

universe u

namespace InvariantsUniversality.GregoryFragment

/-- A square cylinder in the literal enumeration × Baire witness product. -/
structure ForbiddenCylinder where
  width : ℕ
  bits : Fin width → Fin width → Bool
  digits : Fin width → ℕ

def ForbiddenCylinder.matches (b : ForbiddenCylinder) (x : ValueList) (w : ℕ → ℕ) : Prop :=
  (∀ i j : Fin b.width, x i.val j.val = b.bits i j) ∧
    ∀ i : Fin b.width, w i.val = b.digits i

def AvoidsForbidden (F : Set ForbiddenCylinder) (x : ValueList) (w : ℕ → ℕ) : Prop :=
  ∀ b∈F, ¬ b.matches x w

def enumPrefix {D : Type u} (q : ℕ → D) (n : ℕ) : Fin n → D := fun i => q i.val

/-- The four literal local conditions on the predicates D_t(s) in
the analytic-witness construction of ar:hull. -/
structure CommitmentTape {D : Type u} (g : D → Cantor) (F : Set ForbiddenCylinder) where
  asks : (n : ℕ) → (Fin n → D) → List ℕ → Prop
  persist : ∀ {m n : ℕ} (h : m≤n) (s : Fin n → D) (w : List ℕ),
    Injective s → asks m (s ∘ Fin.castLE h) w → asks n s w
  agree : ∀ {n : ℕ} {s : Fin n → D} {w v : List ℕ},
    Injective s → asks n s w → asks n s v →
    ∀ i (hw : i<w.length) (hv : i<v.length), w[i]'hw = v[i]'hv
  dense : ∀ {m : ℕ} (s : Fin m → D), Injective s → ∀ k,
    ∃ (n : ℕ) (h : m≤n) (t : Fin n → D) (w : List ℕ),
      Injective t ∧ t ∘ Fin.castLE h = s ∧ k≤w.length ∧ asks n t w
  avoids : ∀ {n : ℕ} {s : Fin n → D} {w : List ℕ},
    Injective s → asks n s w → ∀ b∈F, ∀ (hn : b.width≤n) (hw : b.width≤w.length),
      ¬ ((∀ i j : Fin b.width, g (s (Fin.castLE hn i)) j.val = b.bits i j) ∧
        ∀ i : Fin b.width, w[i.val]'(i.isLt.trans_le hw) = b.digits i)

theorem CommitmentTape.on_enumPrefix {D : Type u} {g : D → Cantor}
    {F : Set ForbiddenCylinder} (C : CommitmentTape g F)
    {q : ℕ → D} (hq : Injective q) {m n : ℕ} (h : m ≤ n) {w : List ℕ}
    (hm : C.asks m (enumPrefix q m) w) : C.asks n (enumPrefix q n) w := by
  exact C.persist h (enumPrefix q n) w (fun _ _ e => Fin.ext (hq e)) hm

theorem CommitmentTape.same_on_branch {D : Type u} {g : D → Cantor}
    {F : Set ForbiddenCylinder} (C : CommitmentTape g F)
    {q : ℕ → D} (hq : Injective q) {n m : ℕ} {w v : List ℕ}
    (hn : C.asks n (enumPrefix q n) w) (hm : C.asks m (enumPrefix q m) v) :
    ∀ i (hw : i<w.length) (hv : i<v.length), w[i]'hw = v[i]'hv := by
  exact C.agree (fun _ _ e => Fin.ext (hq e)) (C.on_enumPrefix hq (le_max_left n m) hn)
    (C.on_enumPrefix hq (le_max_right n m) hm)

/-- A branch meeting the countable commitment-length demands recovers
one actual Baire witness. The finite consistency checks prove it avoids
every original forbidden cylinder, not just the cylinders explicitly
tested along an arbitrary finite bank. -/
theorem CommitmentTape.recovers_actual_witness {D : Type u} {g : D → Cantor}
    {F : Set ForbiddenCylinder} (C : CommitmentTape g F)
    (q : ℕ → D) (hq : Injective q)
    (meets : ∀ k, ∃ n w, C.asks n (enumPrefix q n) w ∧ k≤w.length) :
    ∃ v : ℕ → ℕ, AvoidsForbidden F (g ∘ q) v ∧
      ∀ n w, C.asks n (enumPrefix q n) w → ∀ i (hi : i<w.length), v i = w[i]'hi := by
  choose n w hAsk hLen using meets
  let v : ℕ → ℕ := fun i => (w (i+1))[i]'((Nat.lt_succ_self i).trans_le (hLen (i+1)))
  have agree (m : ℕ) (t : List ℕ) (hm : C.asks m (enumPrefix q m) t)
      (i : ℕ) (hi : i<t.length) : v i = t[i]'hi :=
    C.same_on_branch hq (hAsk (i+1)) hm i ((Nat.lt_succ_self i).trans_le (hLen (i+1))) hi
  refine ⟨v,fun b hb hmatch => ?_,agree⟩
  let m := max b.width (n b.width)
  have hm : C.asks m (enumPrefix q m) (w b.width) :=
    C.on_enumPrefix hq (le_max_right _ _) (hAsk b.width)
  apply C.avoids (fun _ _ e => Fin.ext (hq e)) hm b hb (le_max_left _ _) (hLen b.width)
  exact ⟨fun i j => hmatch.1 i j,fun i => (agree _ _ hm i.val _).symm.trans (hmatch.2 i)⟩

end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.CommitmentTape.recovers_actual_witness
