import MBV.BpWalk

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1800000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
variable {ρ k : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "N" => Name B
namespace Bip
open scoped Classical
variable {I : Type u} {b : I → Cardinal.{u}}
   {G : ∀ i, BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage (b i))}
   {X H : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ)}
   {d : PosetRO P} {f : DeltaCount.Stage ρ → DeltaCount.Stage ρ → PosetRO P}
local notation "U" => DeltaCount.Stage ρ × DeltaCount.Stage ρ
local notation "S" => DeltaCount.Stage

/-- Ordered pairs with both crossing tests and the diagonal removed. -/
def pairGraph (H : BooleanSimpleGraph B V) : BooleanSimpleGraph B U where
  bit p q := if p = q then ⊥ else H.bit p.1 q.2 ⊓ H.bit q.1 p.2
  symm p q := by
    by_cases h : p = q
    · subst q
      rfl
    rw [ite_eq_right h,ite_eq_right (Ne.symm h),inf_comm]
  loopless _ := ite_eq_left rfl

variable (R : BipBlockRead b G X) (i : I)
def pairImage (f : V → V → B) (x : S (b i)) (p : U) : B :=
  f (R.left i x) p.1 ⊓ f (R.right i x) p.2

theorem pair_inj (hf : MapAt d X H f) (x y : S (b i)) (p : U) (ne : x ≠ y) :
    d ⊓ pairImage R i f x p ⊓ pairImage R i f y p = ⊥ :=
  bot_unique ((inf_le_inf (inf_le_inf le_rfl inf_le_left) inf_le_left).trans_eq
    (hf.inj _ _ _ ((R.inj i).ne ne)))

theorem pair_signs (hf : MapAt d X H f) (x y : S (b i)) (p q : U) :
    d ⊓ pairImage R i f x p ⊓ pairImage R i f y q ⊓ (G i).bit x y =
    d ⊓ pairImage R i f x p ⊓ pairImage R i f y q ⊓ (pairGraph H).bit p q := by
  by_cases e : p = q
  · subst q
    rw [BooleanSimpleGraph.loopless,inf_bot_eq]
    rcases eq_or_ne x y with rfl|ne
    · rw [(G i).loopless,inf_bot_eq]
    rw [pair_inj R i hf x y p ne,bot_inf_eq]
  let c := d ⊓ pairImage R i f x p ⊓ pairImage R i f y q
  have cross (a b : S (b i)) (u v : V) (ha : c ≤ f (R.left i a) u)
      (hb : c ≤ f (R.right i b) v) :
      c ⊓ (G i).bit a b = c ⊓ H.bit u v := by
    have small : c ≤ d ⊓ f (R.left i a) u ⊓ f (R.right i b) v :=
      le_inf (le_inf (inf_le_left.trans inf_le_left) ha) hb
    have eq := hf.signs (R.left i a) (R.right i b) u v
    rw [R.cross] at eq
    exact Plain.subcontext small eq
  have a := cross x y p.1 q.2 (inf_le_left.trans (inf_le_right.trans inf_le_left))
    (inf_le_right.trans inf_le_right)
  have b' := cross y x q.1 p.2 (inf_le_right.trans inf_le_left)
    (inf_le_left.trans (inf_le_right.trans inf_le_right))
  rw [(G i).symm y x] at b'
  change c ⊓ _ = c ⊓ (if p = q then ⊥ else H.bit p.1 q.2 ⊓ H.bit q.1 p.2)
  rw [ite_eq_right e,inf_inf_distrib_left c (H.bit _ _),← a,← b',inf_idem]

theorem read_square (hf : MapAt d X H f) {v a c : V} (ha : d ≤ f (R.a i) a)
    (hc : d ≤ f (R.c i) c) (s : S (b i) × S (b i)) (hs : d ≤ pathSlot H v s (a,c))
    (t : PartialLabels P U (S (b i)))
    (ht : ∀ z, (⨆ j, t.a j z) = around H v s z.1 ⊓ around H v s z.2) :
    ∃ g, MapAt d (G i) (t.traceGraph (pairGraph H)) g := by
  refine t.read_map (pairGraph H) (pairImage R i f) ?_ ?_ (pair_inj R i hf) (pair_signs R i hf) ?_
  · intro x
    apply (le_inf (hf.total (R.left i x)) (hf.total (R.right i x))).trans
    rw [iSup_inf_eq]
    refine iSup_le fun u => ?_
    rw [inf_iSup_eq]
    exact iSup_le fun w => le_iSup_of_le (u,w) le_rfl
  · intro x p q ne
    apply bot_unique
    rcases eq_or_ne p.1 q.1 with e|n
    · exact (inf_le_inf (inf_le_inf le_rfl inf_le_right) inf_le_right).trans_eq
        (hf.unique _ _ _ (show p.2 ≠ q.2 from fun e' => ne (Prod.ext e e')))
    exact (inf_le_inf (inf_le_inf le_rfl inf_le_left) inf_le_left).trans_eq (hf.unique _ _ _ n)
  intro x p
  rw [ht]
  refine le_inf (le_iSup_of_le (a,c) (le_inf (inf_le_left.trans hs) (le_sup_of_le_right ?_)))
    (le_iSup_of_le (a,c) (le_inf (inf_le_left.trans hs) (le_sup_of_le_left ?_)))
  · exact (inf_le_inf le_rfl inf_le_left).trans (hf.neighbor hc (R.onLeft i x) _)
  exact (inf_le_inf le_rfl inf_le_right).trans (hf.neighbor ha (R.onRight i x) _)

#print axioms pairGraph
#print axioms pair_inj
#print axioms pair_signs
#print axioms read_square
end Bip
end MixedBV
end
