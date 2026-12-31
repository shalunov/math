import CohenInternal.Steps
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace CohenWords.Internal
universe u
open Classical Computes RR.Internal.Listing
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {A B G R Z X Y U W H : Real M} {i j k e w : N M}
variable {a b c d : Fn M} {p q s : Op M} {P Q : N M → Real M → Prop}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4700

variable {a₀ x₀ y₀ z₀ u₀ v₀ : M.obj} {F H₀ K L : Γ → M.obj}
variable {T U₀ : M.obj} {n m : N M} {I J : Γ → N M}

open Listing.Path (atTime)
open FirstJump.Prescribed.Internal (OneGeneric)

def Alternates (W : Real M) (n : N M) :=
  ∀ i, S i < n → (bit W i = 1 ↔ bit W (S i) ≠ 1)

/-- The local hypotheses on an actual tuple used for peeling. No part of
this predicate mentions the decoder, a chosen minimum or an output code. -/
def LocalFacts (A W : Real M) (n : N M) (T : M.obj) :=
  ∀ i, i < n →
    (bit W i = 1 → MartinLof (bank A T n i) (atTime M T i) ∧
      ∀ j, i = S j → Mixed A (bank A T n j) (atTime M T j) (atTime M T i)) ∧
    (bit W i ≠ 1 → OneGeneric (bank A T n i) (atTime M T i) ∧
      Category A (bank A T n i) (atTime M T i))

theorem on_letter (h : LocalFacts A W n T) (u : i < n) :
    Fair (M:=M) (degree A) (degree (bank A T n (S i))) ↔ bit W i = 1 := by
  rw [bank_next A T u]
  refine ⟨fun f => byContradiction fun k => ?_,fun l =>
    fair_exists (bank_above _ _ _ _) ((h _ u).1 l).1⟩
  obtain ⟨g,q⟩ := (h _ u).2 k
  exact no_fair q (generic_strict g) f

theorem on_step (a : Alternates W n) (h : LocalFacts A W n T) (u : i < n) :
    degree (bank A T n (S i)) ≠ degree A ∧ Edge (M:=M) (degree A)
      (degree (bank A T n (S i))) (degree (bank A T n i)) := by
  rw [bank_next A T u]
  have l := bank_above A T n i
  by_cases b : bit W i = 1
  · obtain ⟨m,k⟩ := (h _ u).1 b
    refine ⟨fresh l (ml_strict m),fair_step l m ?_⟩
    rcases casesN i with rfl|⟨j,rfl⟩
    · exact .inl (bank_zero _ _ _)
    have v := IU823FO.trans (next _) u
    have d := ((h j v).2 (fun t => ((a _ u).mp t) b)).1
    have q := recover_join (k j rfl) (generic_strict d)
    rw [← bank_next A T v] at q
    exact .inr q
  obtain ⟨g,d⟩ := (h _ u).2 b
  have z := generic_strict g
  refine ⟨fresh l z,category_step d z ?_⟩
  rcases casesN i with rfl|⟨j,rfl⟩
  · exact .inl (bank_zero _ _ _)
  exact .inr ((on_letter h (IU823FO.trans (next _) u)).mpr ((a _ u).mpr b))

def ReadsWord (A W : Real M) (n : N M) (T : M.obj) :=
  let a := degree A
  let x := degree (bank A T n n)
  length (M:=M) a x = n ∧
  (∀ i, M.mem i.v (letters (M:=M) a x) ↔ i < n ∧ bit W i = 1) ∧
  (∀ z, M.mem z (cuts (M:=M) a x) ↔ ∃ i, i ≤ n ∧
    z = M.ordered i.v (degree (bank A T n i)))

theorem read_local (a : Alternates W n) (h : LocalFacts A W n T) : ReadsWord A W n T := by
  obtain ⟨D₀,v,e⟩ := bank_set A T n
  have p : Walk (degree A) (degree (bank A T n n)) n D₀ := by
    refine ⟨v,?_,e _ (refl _),fun i u => ?_⟩
    · rw [e _ (zle _),bank_zero]
    rw [e _ (Sle.mpr u),e _ (.inr u)]
    exact on_step a h u
  refine ⟨length_eq p,fun i => ?_,fun z => ?_⟩
  · rw [letters_iff,length_eq p]
    apply and_congr_right
    intro l
    rw [label,cuts_eq p,e _ (Sle.mpr l)]
    exact on_letter h l
  rw [cuts_eq p,v]
  apply exists_congr
  intro i
  exact and_congr_right fun l => by rw [e _ l]

end CohenWords.Internal
