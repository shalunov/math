import BooleanGraph1795

/-! Boolean-valued bit arrays on ordinal rows. A bit can vary on
arbitrary Boolean pieces independently of the other bits. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
variable {B : Type u} [CompleteBooleanAlgebra B] {o : Ordinal.{u}}

abbrev BitRule (B I : Type u) (κ : Cardinal.{u}) := (I → Color κ) → N.{u} → B
abbrev BitArray (B I : Type u) (κ : Cardinal.{u}) (o : Ordinal.{u}) :=
  o.ToType → BitRule B I κ

def ruleName (d : BitRule B I κ) : Name B :=
  assemble (tupleKey B) (fun t => Power.bits (d t))

def arrayName (a : BitArray B I κ o) : Name B :=
  assemble (indexName B o) (fun j => ruleName (a j))

theorem ruleTyped [Fintype I] (d : BitRule B I κ) :
    mem (ruleName d) (decoders B I κ) = ⊤ := by
  apply (tupleDirectory B I κ).nameTyped
  intro t
  change mem (Power.bits (d t)) (Power.name B ℵ₀) = ⊤
  rw [Power.mem_name,Power.bits_sub]

theorem arrayTyped [Fintype I] (a : BitArray B I κ o) :
    mem (arrayName a) (space (lengthName B o) (decoders B I κ)) = ⊤ :=
  (lengthDirectory B o).nameTyped _ (fun j => ruleTyped (a j))

theorem arrayLookup [Fintype I] (a : BitArray B I κ o) (j : o.ToType)
    (t : I → Color κ) (n : N.{u}) :
    mem (pair (indexName B o j) (ruleName (a j))) (arrayName a) = ⊤ ∧
    mem (pair (tupleKey B t) (Power.bits (a j t))) (ruleName (a j)) = ⊤ ∧
    mem (checked B n) (Power.bits (a j t)) = a j t n := by
  refine ⟨?_,?_,Power.mem_bits _ _⟩
  · exact ((lengthDirectory B o).nameRead _ j _).trans (beq_refl _)
  · exact ((tupleDirectory B I κ).nameRead _ t _).trans (beq_refl _)

theorem bitArrayMiss [Fintype I] [Nontrivial I] {X : I → Type u}
    (h : OnAxes B κ θ X) (ho : o < (2 ^ κ : Cardinal.{u}).ord)
    (a : BitArray B I κ o) :
    ∃ A : Name B, continuum B κ ≤
      mem A (tables B X) ⊓ (row X κ (lengthName B o) (arrayName a) A)ᶜ := by
  obtain ⟨A,ha⟩ := h.lower (lengthName B o) (arrayName a)
  have e : mem (lengthName B o) (ord B (2 ^ κ)) = ⊤ := by
    unfold lengthName IU1794.Extension.ord
    rw [check_mem_exact,ite_eq_left (ordPreset_mem_of_lt ho)]
  rw [arrayTyped,e,inf_top_eq,inf_top_eq] at ha
  exact ⟨A,ha⟩

def atBits (w : Ω) (d : BitRule (Set Ω) I κ) : Rule κ I :=
  fun t => { n | w ∈ d t n }

theorem atPower (w : Ω) (b : N.{u} → Set Ω) :
    EqAt w (Power.bits b) ((bitsCode w).put {n | w ∈ b n}) := by
  have h : Holds w (Power.bits b) (Cantor (Set Ω)) := by
    change w ∈ mem _ (Power.name _ ℵ₀)
    rw [Power.mem_name,Power.bits_sub]
    trivial
  obtain ⟨a,ha⟩ := (bitsCode w).cover _ h
  have e : a = {n | w ∈ b n} := by
    apply Set.ext
    intro i
    change EqAt w (Power.bits b) (bitName Ω a) at ha
    rw [← bitAt (w := w) a i,← (equalAt _ _).mp ha]
    unfold Holds
    rw [Power.mem_bits]
    rfl
  exact e ▸ ha

theorem atRule [Fintype I] (w : Ω) (d : BitRule (Set Ω) I κ) :
    EqAt w (ruleName d) ((rules w I κ).put (atBits w d)) := by
  obtain ⟨f,hf⟩ := (rules w I κ).cover (ruleName d) (by unfold Holds; rw [ruleTyped]; trivial)
  have eq : f = atBits w d := by
    funext t
    apply ((arguments w I κ).read (bitsCode w) hf
      (.refl ((arguments w I κ).put t)) (atPower w (d t))).mp
    change w ∈ mem (pair (tupleKey _ t) (Power.bits (d t))) (ruleName d)
    unfold ruleName
    rw [(tupleDirectory (Set Ω) I κ).nameRead,beq_refl]
    trivial
  exact eq ▸ hf

theorem atArray [Fintype I] (w : Ω) (a : BitArray (Set Ω) I κ o) :
    EqAt w (arrayName a) (((ordinals w o).arrow (rules w I κ)).put
      (fun j => atBits w (a j))) := by
  obtain ⟨f,hf⟩ := ((ordinals w o).arrow (rules w I κ)).cover (arrayName a)
    (by change w ∈ mem _ (space (lengthName _ o) _); rw [arrayTyped]; trivial)
  have eq : f = fun j => atBits w (a j) := by
    funext j
    apply ((ordinals w o).read (rules w I κ) hf
      (.refl ((ordinals w o).put j)) (atRule w (a j))).mp
    change w ∈ mem (pair (indexName _ o j) (ruleName (a j))) (arrayName a)
    unfold arrayName
    rw [(lengthDirectory (Set Ω) o).nameRead,beq_refl]
    trivial
  exact eq ▸ hf

end IU1795.Full
