import PID.Realize
import PID.SmithClosure
import PID.SmithAggregate

/-! A common word interpretation for the two upper bounds. The host-side
operations depend only on the set host and the guesses of the markers. -/
namespace PIDVariant
noncomputable section
open scoped Cardinal Classical
universe u
variable {R Y : Type u} [CommRing R] {P : Signature.{u}} {a b q : Cardinal.{u}}

abbrev Script (P : Signature.{u}) (Y : Type u) :=
  ∀ f : P.Sym, ℕ → (Fin (P.arity f) → Y) → ℕ → Tape Y
abbrev Markers (R : Type u) (P : Signature.{u}) (Y : Type u) :=
  P.sorts → Alphabet R → Y

def run [Countable R] (B : Script P Y) (m : Markers R P Y) (f : P.Sym) :
    MultilinearMap R (fun _ : Fin (P.arity f) => Big R Y) (Big R Y) :=
  realize (fun n x => interpret (m (P.output f)) (B f n x))

section
variable (A : Tensors R P a) (T : ∀ s, Stages R (A.X s))

def display (f : P.Sym) (x : ∀ i, Letter R (A.X (P.input f i))) :
    ℕ → Tape (Letter R (A.X (P.output f))) :=
  (T (P.output f)).message (A.op f (fun i => tagVal (x i)))

abbrev Labels (Y : Type u) := ∀ s, Letter R (A.X s) ↪ Y

def Reads (B : Script P Y) (m : Markers R P Y) (e : Labels A Y) : Prop :=
  (∀ s, m s = e s ∘ token R (A.X s)) ∧
  ∀ f n (x : ∀ i, Letter R (A.X (P.input f i))) t j k, B f n (fun i => e (P.input f i) (x i)) t j k =
    e (P.output f) (display A T f x t j k)

theorem run_reads [Countable R] {B : Script P Y} {m : Markers R P Y} {e : Labels A Y}
    (hr : Reads A T B m e) (f : P.Sym) (x : ∀ i, A.X (P.input f i)) :
    run B m f (fun i => (T (P.input f i)).embed (e _) (x i)) =
      (T (P.output f)).embed (e _) (A.op f x) := by
  apply realize_matches (fun n z => interpret (m (P.output f)) (B f n z))
    (fun i => T (P.input f i)) (fun i => e (P.input f i))
    (((T (P.output f)).embed (e _)).compMultilinearMap (A.op f))
  intro n z
  have he : B f n (fun i => e (P.input f i) (z i)) =
      fun t j k => e (P.output f) (display A T f z t j k) :=
    funext fun t => funext fun j => funext fun k => hr.2 f n z t j k
  rw [he,hr.1]
  exact (T (P.output f)).interpret_message (e _) (A.op f (fun i => tagVal (z i)))

end

def plan (A : Tensors R P a) [Countable R] [IsDomain R] [IsPrincipalIdealRing R] (s : P.sorts) :
    Stages R (A.X s) := (cyclic_stages R (A.X s)).some

theorem combine_guesses (hb : ℵ₀ ≤ b) {I : Type u} (hi : #I ≤ q)
    (G : I → Type u) (hg : ∀ i, #(G i) ≤ b) (H : ∀ i, G i → Tensors R P b)
    (h : ∀ A : Tensors R P a, ∃ i g, PureReceives A (H i g)) :
    PureCover R P a b q := by
  choose D hd using fun i => aggregate_hosts hb (hg i) (H i)
  refine ⟨I,hi,D,fun A => ?_⟩
  obtain ⟨i,g,hg⟩ := h A
  exact ⟨i,hg.trans (hd i g)⟩

#print axioms run_reads
#print axioms combine_guesses
end
end PIDVariant
