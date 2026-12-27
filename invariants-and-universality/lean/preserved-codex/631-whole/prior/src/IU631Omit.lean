import IU631Mixed

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}


/-- Cylinders are indexed by their bit cutoff and one finite natural bitmask. -/
def cylinder (p : Chart) (m l : ℕ) : Set (Slots p → InvariantsUniversality.Chapter6.Thinning.C) :=
  {x | ∀ a i, i < m → x a i =
    l.testBit (Nat.pair (Nat.pair a.val.1 a.val.2.toNat) i)}

structure Cover (Z : TransitiveZF M) (p : Chart) where
  opens : ℕ → Set (Slots p → InvariantsUniversality.Chapter6.Thinning.C)
  ho : ∀ j, IsOpen (opens j)
  hd : ∀ j, Dense (opens j)
  coded : D (((N Z).prod (N Z)).prod (N Z))
    (fun x => cylinder p x.1.2 x.2 ⊆ opens x.1.1)

def NullChart (Z : TransitiveZF M) (p : Chart) (S : Set (Slots p → RealM M)) :=
  ∃ t : Cover Z p, ∀ x ∈ S, ¬ ∀ j, (fun a => (x a).val) ∈ t.opens j

def Cover.test {p : Chart} (t : Cover Z p) (j : ℕ) : InvariantsUniversality.Chapter6.Thinning.Test (fun k => {k}) where
  use := Set.range p.slot
  marker := p.mark
  doubled := fun k h₁ h₂ => ⟨k,p.double k h₁ h₂,Finset.mem_singleton_self _⟩
  U := t.opens j
  ho := t.ho j
  hd := t.hd j

/-- Apply the unmodified singleton-dependency receiver. Its output here is deliberately
kept at the ambient type given by that theorem. -/
theorem ambientReceiver (T : ∀ p : Chart, Cover Z p) :
    ∃ f : ℕ → InvariantsUniversality.Chapter6.Thinning.C → InvariantsUniversality.Chapter6.Thinning.C, (∀ j, Continuous (f j) ∧ Function.Injective (f j) ∧
      ∀ x y, E0 (f j x) (f j y) ↔ E0 x y) ∧
    ∀ (p : Chart) (j : ℕ) (x : Bool → InvariantsUniversality.Chapter6.Thinning.Grid),
      (∀ k, p.mark = some k → ¬ E0 (x false k) (x true k)) →
      (fun a : Slots p => f a.val.1 (x a.val.2 a.val.1)) ∈ (T p).opens j := by
  obtain ⟨f,hf,hp⟩ := InvariantsUniversality.Chapter6.Thinning.individual_reductions
    (fun a : Chart × ℕ => (T a.1).test a.2)
  exact ⟨f,hf,fun p j x => hp (p,j) x⟩

def Passes (R : RowsIn Z) (T : ∀ p : Chart, Cover Z p) : Prop :=
  ∀ (p : Chart) (j : ℕ) (x : Bool → ℕ → RealM M),
    (∀ k, p.mark = some k → ¬ E0 (x false k).val (x true k).val) →
    (fun a : Slots p => (R.row a.val.1 (x a.val.2 a.val.1)).val) ∈ (T p).opens j

def shownTuple (p : Chart) (s : Fin 3 → Tag κ) (x : Slots p → RealM M) :=
  fun i => (q (x (p.atPos i)),s i)

def fiber (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (b : Tag κ → ℕ)
    (w : U) (p : Chart) (s : Fin 3 → Tag κ) (z : QuotM M) :
    Set (Slots p → RealM M) :=
  {x | Mixed (b ∘ s) ∧ (∀ i, (p.slot i).1 = b (s i)) ∧
    Function.Injective (shownTuple p s x) ∧
    ∃ y, edge w (graph (X Z h) (shownTuple p s x)) ((X Z h).c (z,y))}

theorem invariant {p : Chart} {s : Fin 3 → Tag κ} {z : QuotM M}
    {x y : Slots p → RealM M} (e : ∀ i, E0 (x i).val (y i).val) :
    x ∈ fiber Z h b w p s z ↔ y ∈ fiber Z h b w p s z := by
  have k : shownTuple p s x = shownTuple p s y := funext fun i =>
    Prod.ext ((q_eq _ _).mpr (e _)) rfl
  simp only [fiber,Set.mem_ofPred_eq,k]

theorem disjoint {p : Chart} {s : Fin 3 → Tag κ} {z u : QuotM M}
    (hw : Witness (X Z h) 3 (graph (X Z h)) w)
    {x : Slots p → RealM M} (a : x ∈ fiber Z h b w p s z)
    (d : x ∈ fiber Z h b w p s u) : z = u := by
  obtain ⟨_,_,i,y,e⟩ := a
  obtain ⟨_,_,_,t,f⟩ := d
  exact (Prod.mk.inj (hw.1.single i e f)).1

def one : Chart := ⟨fun _ => (0,false),none,by rintro _ _ ⟨_,e⟩; cases e⟩
def heavy (Z : TransitiveZF M) (h : κ.toZFSet ∈ M) (b : Tag κ → ℕ)
    (w : U) (p : Chart) (s : Fin 3 → Tag κ) : Set (Slots one → RealM M) :=
  {x | ¬ NullChart Z p (fiber Z h b w p s (q (x (one.atPos 0))))}

/-- The category inputs only concern the indicated indexed families of internal
chart predicates. No closure under arbitrary externally indexed unions is used. -/
theorem omitLabel (hw : Witness (X Z h) 3 (graph (X Z h)) w)
    (nontrivial : ¬ NullChart Z one Set.univ)
    (single : ∀ S : Set (Slots one → RealM M),
      (∀ x ∈ S, ∀ y ∈ S, q (x (one.atPos 0)) = q (y (one.atPos 0))) → NullChart Z one S)
    (zeroOne : ∀ p s z u,
      ¬ NullChart Z p (fiber Z h b w p s z) → ¬ NullChart Z p (fiber Z h b w p s u) →
        ∃ x, x ∈ fiber Z h b w p s z ∧ x ∈ fiber Z h b w p s u)
    (targetUnion : (∀ p s, NullChart Z one (heavy Z h b w p s)) →
      NullChart Z one (⋃ p, ⋃ s, heavy Z h b w p s))
    (chartUnion : ∀ p z, (∀ s, NullChart Z p (fiber Z h b w p s z)) →
      NullChart Z p (⋃ s, fiber Z h b w p s z)) :
    ∃ z, ∀ p, NullChart Z p (⋃ s, fiber Z h b w p s z) := by
  have small := targetUnion (by
    intro p s
    apply single
    intro x hx y hy
    obtain ⟨v,hv,hv'⟩ := zeroOne p s _ _ hx hy
    exact disjoint hw hv hv')
  obtain ⟨x,hx⟩ : ∃ x, x ∉ ⋃ p, ⋃ s, heavy Z h b w p s := by
    by_contra! hh
    rw [Set.eq_univ_of_forall hh] at small
    exact nontrivial small
  refine ⟨q (x (one.atPos 0)),fun p => chartUnion p _ (fun s => ?_)⟩
  exact Classical.byContradiction fun e =>
    hx (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨s,e⟩⟩)

end IU631
