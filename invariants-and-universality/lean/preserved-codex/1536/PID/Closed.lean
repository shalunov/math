import PID.Program

/-! Countably closed host bound. Duplicate only the original symbols.
One marker guess is shared across all symbol occurrences of each sort. -/
namespace PIDVariant
noncomputable section
open scoped Classical Cardinal
universe u
variable {R : Type u} [CommRing R] {P : Signature.{u}} {a b q : Cardinal.{u}}

abbrev Digit := ℕ × ℕ × ℕ × Bool
def digits : Digit ↪ ℕ :=
  ⟨(exists_injective_nat Digit).choose,(exists_injective_nat Digit).choose_spec⟩

def copyData [Countable R] [IsDomain R] [IsPrincipalIdealRing R]
    (ha : ℵ₀ ≤ a) (A : Tensors R P a) : Sets (countableSignatureCopies P) a where
  X s := Letter R (A.X s)
  size s := letter_size ha (A.size s)
  inh _ := ⟨token R _ none⟩
  op f x :=
    let p := Function.invFun digits f.2
    display A (plan A) f.1 x p.2.1 p.2.2.1 p.2.2.2

def slots (H : Sets (countableSignatureCopies P) b) (s : P.sorts) : H.X s ↪ b.out :=
  ((Cardinal.le_def _ _).mp ((H.size s).trans_eq (Cardinal.mk_out b).symm)).some

def copyScript (H : Sets (countableSignatureCopies P) b) : Script P b.out :=
  letI : ∀ s, Nonempty (H.X s) := H.inh
  fun f n z t j k => slots H (P.output f)
    (H.op (f,digits (n,t,j,k)) (fun i => Function.invFun (slots H (P.input f i)) (z i)))

theorem copy_reads [Countable R] [IsDomain R] [IsPrincipalIdealRing R]
    (ha : ℵ₀ ≤ a) (A : Tensors R P a) (H : Sets (countableSignatureCopies P) b)
    (h : SetReceives (copyData ha A) H) :
    ∃ (m : Markers R P b.out) (e : Labels A b.out), Reads A (plan A) (copyScript H) m e := by
  obtain ⟨u,hu⟩ := h
  let e : Labels A b.out := fun s => (u s).trans (slots H s)
  refine ⟨fun s => e s ∘ token R (A.X s), e, fun _ => rfl, ?_⟩
  intro f n x t j k
  let p : Digit := (n,t,j,k)
  let hne : ∀ s : P.sorts, Nonempty (H.X s) := H.inh
  have he (i : Fin (P.arity f)) :
      Function.invFun (slots H (P.input f i)) (e (P.input f i) (x i)) = u (P.input f i) (x i) :=
    Function.leftInverse_invFun (slots H (P.input f i)).injective _
  have hh := hu (f,digits p) x
  change H.op (f,digits p) (fun i => u (P.input f i) (x i)) = u (P.output f)
    (display A (plan A) f x (Function.invFun digits (digits p)).2.1
      (Function.invFun digits (digits p)).2.2.1 (Function.invFun digits (digits p)).2.2.2) at hh
  rw [Function.leftInverse_invFun digits.injective p] at hh
  exact congrArg (slots H (P.output f)) ((congrArg (H.op (f,digits p)) (funext he)).trans hh)

def closedHost [Countable R] (hb : ℵ₀ ≤ b) (hpow : b ^ ℵ₀ = b)
    (H : Sets (countableSignatureCopies P) b) (m : Markers R P b.out) : Tensors R P b where
  X _ := Big R b.out
  size _ := (reduced_card R (bank_size (R := R) hb (Cardinal.mk_out b).le)).trans_eq hpow
  op := run (copyScript H) m

theorem marker_size (R : Type u) [Countable R] (P : Signature.{u}) [Countable P.sorts]
    (hb : ℵ₀ ≤ b) (hp : b ^ ℵ₀ = b) : #(Markers R P b.out) ≤ b := by
  let e : Markers R P b.out ≃ ((P.sorts × Alphabet R) → b.out) :=
    ⟨fun f x => f x.1 x.2, fun g s c => g (s,c),fun _ => rfl,fun _ => rfl⟩
  rw [Cardinal.mk_congr e,Cardinal.mk_arrow,Cardinal.lift_id,Cardinal.lift_id,Cardinal.mk_out]
  exact (Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le hb))
    Cardinal.mk_le_aleph0).trans_eq hp

theorem closed_to_pure (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Countable R] {P : Signature.{u}} [Countable P.sorts] {a b q : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hab : a ≤ b) (hpow : b ^ ℵ₀ = b) (h : SetCover P a b q) :
    PureCover R P a b q := by
  obtain ⟨I,hI,H,hH⟩ := sorted_countable_duplication ha hpow q h
  let hb := ha.trans hab
  refine combine_guesses hb hI (fun _ => Markers R P b.out) (fun _ => marker_size R P hb hpow)
    (fun i => closedHost hb hpow (H i)) ?_
  intro A
  obtain ⟨i,hi⟩ := hH (copyData ha A)
  obtain ⟨m,e,hr⟩ := copy_reads ha A (H i) hi
  exact ⟨i,m,fun s => (plan A s).embed (e s),fun s => (plan A s).embed_pure (e s),
    run_reads A (plan A) hr⟩

#print axioms closed_to_pure
end
end PIDVariant
