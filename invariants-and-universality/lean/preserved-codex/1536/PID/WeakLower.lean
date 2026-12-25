import PID.Lower

/-! Weak arrays as in (uni:weak): only the output label is required to be
injective. One operation with the designated arity suffices for the lower
bound even when its sorts repeat. -/

open Cardinal
open scoped Classical
universe u
namespace PIDVariant
noncomputable section

abbrev Letters (a : Cardinal.{u}) := a.ord.ToType
abbrev WeakArray (r : ℕ) (a : Cardinal.{u}) := (Fin r → Letters a) → Letters a

variable {P : Signature.{u}} {r : ℕ} {a b q : Cardinal.{u}}

def WeakReceives (A : WeakArray r a) (H : WeakArray r b) : Prop :=
  ∃ (l : Fin r → Letters a → Letters b) (s : Letters a ↪ Letters b),
    ∀ x, H (fun i => l i (x i)) = s (A x)

def WeakCover (r : ℕ) (a b q : Cardinal.{u}) : Prop :=
  ∃ (I : Type u) (_ : #I ≤ q) (host : I → WeakArray r b),
    ∀ A : WeakArray r a, ∃ i, WeakReceives A (host i)

def WeakNumber (r : ℕ) (a b : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | WeakCover r a b q}

def HasLargestArity (P : Signature.{u}) (r : ℕ) : Prop :=
  (∀ f, P.arity f ≤ r) ∧ ∃ f, P.arity f = r

def NoOutputReused (P : Signature.{u}) : Prop :=
  ∀ (f g : P.Sym) (i : Fin (P.arity g)), P.output f ≠ P.input g i

def lettersEmbed {X : Type u} (h : #X ≤ a) : X ↪ Letters a :=
  ((le_def X (Letters a)).mp (h.trans_eq (mk_ord_toType a).symm)).some

def letter (ha : ℵ₀ ≤ a) : Letters a :=
  Classical.choice (mk_ne_zero_iff.mp (show #(Letters a) ≠ 0 by
    rw [mk_ord_toType]
    exact ne_of_gt (aleph0_pos.trans_le ha)))

theorem weak_minimum (r : ℕ) (ha : ℵ₀ ≤ a) (hab : a ≤ b) :
    IsLeast {q | WeakCover r a b q} (WeakNumber r a b) := by
  let j := lettersEmbed ((mk_ord_toType a).trans_le hab)
  have : Nonempty (Letters a) := ⟨letter ha⟩
  have hex : {q | WeakCover r a b q}.Nonempty := by
    refine ⟨#(WeakArray r b), WeakArray r b, le_rfl, id, fun A => ?_⟩
    refine ⟨fun y => j (A (fun i => Function.invFun j (y i))), fun _ => j, j, fun x => ?_⟩
    simp only [id_eq, Function.leftInverse_invFun j.injective (x _)]
  exact ⟨csInf_mem hex, fun _ h => csInf_le (OrderBot.bddBelow _) h⟩

def readLetters (H : Sets P b) (s : P.sorts) : Letters b → H.X s :=
  letI := H.inh s
  Function.invFun (lettersEmbed (H.size s))

theorem readLetters_embed (H : Sets P b) (s : P.sorts) (x : H.X s) :
    readLetters H s (lettersEmbed (H.size s) x) = x := by
  have := H.inh s
  exact Function.leftInverse_invFun (lettersEmbed (H.size s)).injective x

def weakRead (H : Sets P b) (f : P.Sym) : WeakArray (P.arity f) b :=
  fun v => lettersEmbed (H.size (P.output f))
    (H.op f (fun i => readLetters H (P.input f i) (v i)))

def weakGuest (ha : ℵ₀ ≤ a) (f : P.Sym) (T : WeakArray (P.arity f) a) : Sets P a where
  X _ := Letters a
  size _ := (mk_ord_toType a).le
  inh _ := ⟨letter ha⟩
  op g x := if h : f = g then T (fun i => x (h ▸ i)) else letter ha

theorem SetCover.toWeak (h : SetCover P a b q) (ha : ℵ₀ ≤ a) (f : P.Sym) :
    WeakCover (P.arity f) a b q := by
  obtain ⟨I, hi, host, hh⟩ := h
  refine ⟨I, hi, fun i => weakRead (host i) f, fun T => ?_⟩
  obtain ⟨i, e, he⟩ := hh (weakGuest ha f T)
  let H := host i
  refine ⟨i, fun j x => lettersEmbed (H.size (P.input f j)) (e (P.input f j) x),
    (e (P.output f)).trans (lettersEmbed (H.size (P.output f))), fun x => ?_⟩
  change weakRead H f _ = lettersEmbed (H.size (P.output f)) (e (P.output f) (T x))
  unfold weakRead
  simp only [readLetters_embed]
  exact congrArg (lettersEmbed (H.size (P.output f))) (by simpa [weakGuest] using he f x)

theorem TensorCover.toWeak {R : Type u} [CommRing R] [Nontrivial R] [Countable R]
    (h : TensorCover R P a b q) (ha : ℵ₀ ≤ a) (f : P.Sym) : WeakCover (P.arity f) a b q :=
  (h.toSet ha).toWeak ha f

#print axioms weak_minimum
#print axioms TensorCover.toWeak

end
end PIDVariant
