import PID.Cut
import PID.Closed

/-! At arbitrary infinite bounds the seed also interprets unary operations
on element names. Their sequence classes generate the small host. -/
namespace PIDVariant
noncomputable section
open scoped Cardinal Classical
universe u
variable {R : Type u} [CommRing R] {P : Signature.{u}} {a b q : Cardinal.{u}}

abbrev WordIndex (P : Signature.{u}) :=
  (P.Sym × Digit) ⊕ (P.sorts × ℕ × ℕ × Bool)

def extra (P : Signature.{u}) : Signature.{u} where
  sorts := P.sorts
  Sym := WordIndex P
  arity
    | .inl p => P.arity p.1
    | .inr _ => 1
  positive
    | .inl p => P.positive p.1
    | .inr _ => Nat.one_pos
  input
    | .inl p => P.input p.1
    | .inr p => fun _ => p.1
  output
    | .inl p => P.output p.1
    | .inr p => p.1

section
variable [IsDomain R] [IsPrincipalIdealRing R] [Countable R]
    (ha : ℵ₀ ≤ a) (A : Tensors R P a)

def extraData : Sets (extra P) a where
  X s := Letter R (A.X s)
  size s := letter_size ha (A.size s)
  inh _ := ⟨token R _ none⟩
  op
    | .inl (f,_,n,j,k), x => display A (plan A) f x n j k
    | .inr (s,n,j,k), x => (plan A s).message (tagVal (x (0 : Fin 1))) n j k

variable (tags : P.sorts × Alphabet R ↪ ℕ)

def markOf (z : P.sorts × Alphabet R) : SortedGuestName (extraData ha A) :=
  ⟨z.1, token R _ z.2⟩

def marked (n : ℕ) : Option (SortedGuestName (extraData ha A)) :=
  if h : ∃ z, tags z = n then some (markOf ha A h.choose) else none

theorem marked_on (s : P.sorts) (c : Alphabet R) :
    marked ha A tags (tags (s,c)) = some ⟨s,token R _ c⟩ := by
  have h : ∃ z, tags z = tags (s,c) := ⟨_,rfl⟩
  rw [marked,dite_eq_left h,tags.injective h.choose_spec]
  rfl
end

variable (numbers : WordIndex P ↪ ℕ) (H : Binary b) (o : H.X)

def seedScript : Script P H.X :=
  fun f n x t j k =>
    seedOpTerm (S := extra P) numbers H.mul o (.inl (f,n,t,j,k)) x

def seedQueries : Queries P H.X :=
  fun s x t j k =>
    seedOpTerm (S := extra P) numbers H.mul o (.inr (s,t,j,k)) (fun _ => x)

def seedMarkers (tags : P.sorts × Alphabet R ↪ ℕ) : Markers R P H.X :=
  fun s c => seedConstantTerm H.mul o (tags (s,c))

theorem binary_to_pure (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Countable R] {P : Signature.{u}} [Countable P.sorts] [Countable P.Sym]
    {a b q : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ b) (h : BinaryCover a b q) :
    PureCover R P a b q := by
  have hs : Countable (extra P).sorts := inferInstanceAs (Countable P.sorts)
  have hf : Countable (extra P).Sym := inferInstanceAs (Countable (WordIndex P))
  obtain ⟨fn,hfn⟩ := exists_injective_nat (WordIndex P)
  obtain ⟨ft,hft⟩ := exists_injective_nat (P.sorts × Alphabet R)
  let num : WordIndex P ↪ ℕ := ⟨fn,hfn⟩
  let tag : P.sorts × Alphabet R ↪ ℕ := ⟨ft,hft⟩
  obtain ⟨I,hI,F,hF⟩ := h
  let hb := ha.trans hab
  choose D hd using fun (i : I) (z : (F i).X) =>
    cut_host (a := a) hb (F i).size (seedScript num (F i) z) (seedMarkers (F i) z tag)
      (seedQueries num (F i) z)
  refine combine_guesses hb hI (fun i => (F i).X) (fun i => (F i).size) D ?_
  intro A
  obtain ⟨i,hi⟩ := hF (seedBinaryGuest (extraData ha A) ha num (marked ha A tag))
  obtain ⟨z,e,he,hm⟩ := seedBinaryGuest_reads (extraData ha A) ha num (marked ha A tag) (F i) hi
  refine ⟨i,z,hd i z A e ⟨?_,?_⟩ ?_⟩
  · intro s
    funext c
    exact hm (tag (s,c)) _ (marked_on ha A tag s c)
  · intro f n x t j k
    exact he (.inl (f,n,t,j,k)) x
  · intro s x t j k
    exact he (.inr (s,t,j,k)) (fun _ => .inr (.inl x))

#print axioms binary_to_pure
#print axioms closed_to_pure
end
end PIDVariant
