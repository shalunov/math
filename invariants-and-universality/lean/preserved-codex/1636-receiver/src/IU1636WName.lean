import UniFSigma1633
import IU1636Square

/-! Convert the mixed square into the precise singleton W-name statement
of §§16.3.1 and 16.3.3. The named labelling is chosen once per target.
The value at a site is checked locally on a pair of label pieces. -/
noncomputable section
namespace IU.Model1636
open Cardinal EastonBV EastonBV.Name EastonGround IU1631 IU1632 IU1633

variable {P : Type} [Preorder P] {κ : Cardinal.{0}}
local notation "B" => PosetRO P
local notation "K" => Color κ

def squareProj (κ : Cardinal.{0}) (i : Fin 2) (x : Fin 2 → Color κ) := x i

abbrev systemAt (κ : Cardinal.{0}) := pattern (X := fun _ => Color κ) (squareProj κ)

def NamedOne (D : Type) [CompleteBooleanAlgebra D] (κ : Cardinal.{0}) : Prop :=
  ∃ L : Name D, (systemAt κ).coversTruth κ (1 : Cardinal.{0}).ord L = ⊤

theorem pieces_cases {D X : Type} [CompleteBooleanAlgebra D] {p q : D} (u : Index D X)
    (h : ∀ i, p ⊓ u.piece i ≤ q) : p ≤ q := by
  simpa only [← inf_iSup_eq,u.total,inf_top_eq] using iSup_le h

theorem square_to_name (hκ : ℵ₀ ≤ κ) (hs : ColorSquare P K K) : NamedOne B κ := by
  obtain ⟨H,hH⟩ := hs
  let F (t : Fin 2 → K) := H (t 0) (t 1)
  let d := zeroColor hκ
  let τ := (1 : Cardinal.{0}).ord
  have hj : Nonempty τ.ToType := mk_ne_zero_iff.mp (by
    rw [mk_toType]
    exact (card_ord _).trans_ne one_ne_zero)
  let j := hj.some
  let D := fun _ : τ.ToType × (systemAt κ).decoder => interpolate d F
  refine ⟨graph D, top_unique (le_inf ?_ (le_iInf fun A => le_himp_iff.mpr ?_))⟩
  · refine le_inf (Raw.family_graph D).1.ge (le_iInf fun k => le_iInf fun l => ?_)
    exact (interpolate_typed d F _ (graph_read D (k,l))).ge
  rw [top_inf_eq]
  let p := typed (systemAt κ).Entry κ A
  have ha : p ≤ typed (systemAt κ).Entry κ A := le_rfl
  let T (x : Fin 2 → K) := array d ha ⟨PUnit.unit,x⟩
  let duo (x y : K) (i : Fin 2) := if i = 0 then x else y
  have eta (x : Fin 2 → K) : duo (x 0) (x 1) = x := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨f,g,hfg⟩ := hH (fun x y => T (duo x y))
  let side (n : Fin 2) (a : K) := if n = 0 then f a else g a
  let lab (z : (systemAt κ).Key) := denote (side z.1 z.2)
  refine le_iSup_of_le j (le_iSup_of_le (graph lab)
    (le_inf (le_top.trans (graph_typed lab (κ := κ) (fun _ => denote_mem _)).ge) (le_iInf ?_)))
  rintro ⟨⟨⟩,x⟩
  change (Fin 2 → K) at x
  refine pieces_cases (f (x 0)) fun i => pieces_cases (g (x 1)) fun k => ?_
  let q := p ⊓ (f (x 0)).piece i ⊓ (g (x 1)).piece k
  let t := duo i k
  have hout : q ≤ beq (denote (F t)) (Raw.read A (⟨PUnit.unit,x⟩ : (systemAt κ).Entry)) := by
    have hx := array_at d ha ⟨PUnit.unit,x⟩
    rw [beq_symm] at hx
    apply le_trans _ (beq_trans _ (denote (T x)) _)
    refine le_inf ?_ ((inf_le_left.trans inf_le_left).trans hx)
    rw [denote_agree]
    refine pieces_cases (T x) fun a => le_iSup_of_le a (le_inf ?_ inf_le_right)
    have he := hfg (x 0) (x 1) i k a
    rw [eta] at he
    exact (le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (inf_le_left.trans inf_le_right)) inf_le_right).trans he
  have hdec := (graph_read D (j,PUnit.unit)).ge.trans_eq (beq_symm _ _)
  refine transport (le_top.trans hdec) ?_ hout (le_top.trans (interpolate_ground d F t).ge)
  intro n
  change Fin 2 at n
  let z : (systemAt κ).Key := ⟨n,x n⟩
  refine le_trans (le_inf ?_ (le_top.trans ((graph_read lab z).ge.trans_eq (beq_symm _ _))))
    (beq_trans _ (lab z) _)
  rw [beq_symm]
  fin_cases n
  · exact (inf_le_left.trans inf_le_right).trans (denote_at (f (x 0)) i).ge
  · exact inf_le_right.trans (denote_at (g (x 1)) k).ge

#print axioms square_to_name
end IU.Model1636
