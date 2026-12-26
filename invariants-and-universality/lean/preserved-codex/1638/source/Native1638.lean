import IU1637Omitted
import Permutation1638
import Square1638

/-! §16.3.8. The producer boundary is the independent module's native
AddLower, on the ordinary order AddPoset. No implication between cardinal
bounds is accepted as a parameter of the spectrum theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonGround IU1637Cohen IU1632 IU.Root.Packing
universe u
variable {a b θ : Cardinal.{u}} {J P : Type u} [Preorder P]

def asLabels (f : Slot a → Index (PosetRO P) (Slot b)) : IU1637.Labels P a b where
  cell i := (f i).piece
  total i := (f i).total
  unique i _ _ h := (f i).apart h

def asTable (D : Named (PosetRO P) 2 b Bitslot.{u}) : IU1637.Table P b :=
  fun i k => (D (twoRecord i k)).piece yes

theorem matches_of_reads {s : PosetRO P} {H : Named (PosetRO P) 2 b Bitslot.{u}}
    (A : IU1637.Table P a) {f : Labels (PosetRO P) 2 a b}
    (h : Reads s H (fun x => binaryName (A (x 0) (x 1))) f) :
    s ≤ IU1637.matchesTable A (asTable H) (asLabels (f 0)) (asLabels (f 1)) := by
  refine le_iInf fun x => le_iInf fun y => le_iInf fun i => le_iInf fun k =>
    le_himp_iff.2 ?_
  have h' := pairDecisions (D := Function.uncurry A) h x y i k
  change s ⊓ ((f 0 x).piece i ⊓ (f 1 y).piece k) ≤ LockedRows.biimp (A x y) (asTable H i k)
  rw [← inf_assoc]
  apply le_inf (le_himp_iff.2 h'.1)
  apply le_himp_iff.2
  conv_rhs => rw [← compl_compl (A x y)]
  apply le_compl_iff_disjoint_right.2
  apply disjoint_iff_inf_le.2
  rw [inf_right_comm]
  exact (inf_le_inf_right _ h'.2).trans_eq compl_inf_eq_bot

/-- Choose one actual condition. For each guest the same refinements,
index and two label maps work for the producer's Boolean formula. -/
theorem native_covers {c : PosetRO P} (hc : ⊥ < c)
    {D : J → Named (PosetRO P) 2 b Bitslot.{u}} (h : Covers a c D) :
    ∃ p : P, condition p ≤ c ∧ IU1637.Covers a p (fun m => asTable (D m)) := by
  have he : ∃ p : P, condition p ≤ c := by
    by_contra hn
    apply hc.not_ge
    intro p hpc
    exact (hn ⟨p,(condition_le_iff _ _).2 hpc⟩).elim
  obtain ⟨p,hp⟩ := he
  refine ⟨p,hp,fun A => hp.trans ?_⟩
  let d := ⨆ m, ⨆ F, ⨆ G, IU1637.matchesTable A (asTable (D m)) F G
  change c ≤ d
  by_contra hn
  have hq : ⊥ < c ⊓ dᶜ := bot_lt_iff_ne_bot.2 fun hz =>
    hn ((le_compl_iff_disjoint_right.2 (disjoint_iff.2 hz)).trans_eq (compl_compl d))
  obtain ⟨m,f,s,hs,hsq,hr⟩ := h (fun x => binaryName (A (x 0) (x 1))) _ hq inf_le_left
  have hsd : s ≤ d := le_iSup_of_le m (le_iSup_of_le (asLabels (f 0))
    (le_iSup_of_le (asLabels (f 1)) (matches_of_reads A hr)))
  exact hs.not_ge ((le_inf hsd (hsq.trans inf_le_right)).trans_eq inf_compl_eq_bot)

/-- The fixed supports and their projected cover come from the producer.
A single condition witnesses its coverage hypothesis. -/
theorem native_cover_lower (h : Radii ℵ₀ a b θ) (h₇ : IU1637.AddLower ℵ₀ a b θ)
    {p : AddRO θ} (hp : ⊥ < p) {D : J → Named (AddRO θ) 2 b Bitslot.{u}}
    (hc : Covers a p D) :
    ∃ S : J → Set (Word ℵ₀ θ), (∀ j, #(S j) ≤ b) ∧
      (∀ j i k, Supported (IU1637.addCoords (columns le_rfl h) (S j)) (asTable (D j) i k)) ∧
      (∀ Y : Set (Slot θ), #Y ≤ a → ∃ j, Y ⊆ Prod.fst '' S j) ∧ C θ b a ≤ #J := by
  obtain ⟨S,hS,hs,_,projected⟩ := IU1637.add_fixed_ground_cover isRegular_aleph0 h
    (powerlt_aleph0 le_rfl).le (fun j => asTable (D j))
  obtain ⟨q,_,hq⟩ := native_covers hp hc
  refine ⟨S,hS,hs,projected q hq,?_⟩
  rw [C_eq_cover h.guest]
  exact (h₇ isRegular_aleph0 h (powerlt_aleph0 le_rfl) J _ q hq).2.1

end IU1638
end
#print axioms IU1638.C_eq_cover
#print axioms IU1638.matches_of_reads
#print axioms IU1638.native_covers
#print axioms IU1638.native_cover_lower
