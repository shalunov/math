import Trace1638
import Upper1638

/-! §16.3.8. Read a binary square on requested row and column sets of
size at most λ. Both output decisions are compared at the very same tuple. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1638
open Cardinal EastonGround IU1637Cohen IU1632 IU.Root.Packing
universe u
variable {B I K J : Type u} [CompleteBooleanAlgebra B]
  {a b θ : Cardinal.{u}}

def yes : Bitslot.{u} := ⟨true⟩
def no : Bitslot.{u} := ⟨false⟩

def binaryName (d : B) : Index B Bitslot.{u} where
  piece i := if i.down then d else dᶜ
  total := by
    apply top_unique
    rw [← sup_compl_eq_top (x := d)]
    exact sup_le (le_iSup (fun i : Bitslot.{u} => if i.down then d else dᶜ) yes)
      (le_iSup (fun i : Bitslot.{u} => if i.down then d else dᶜ) no)
  apart := by
    rintro ⟨_|_⟩ ⟨_|_⟩ h
    · exact (h rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (h rfl).elim

def host (H : Named (RO θ) 2 b Bitslot.{u}) : BitTable θ b :=
  fun i k => (H (twoRecord i k)).piece yes

theorem below_condition {p : RO θ} (hp : ⊥ < p) :
    ∃ q : Cohen ℵ₀ θ, condition q ≤ p := by
  by_contra hn
  apply hp.not_ge
  intro q hq
  exact (hn ⟨q,(condition_le_iff _ _).2 hq⟩).elim

theorem pairDecisions {H : Named B 2 b Bitslot.{u}} {p : B}
    {D : Slot a × Slot a → B} {f : Labels B 2 a b}
    (hr : Reads p H (fun t => binaryName (D (t 0,t 1))) f) (x y : Slot a) :
    ∀ i k, (p ⊓ (f 0 x).piece i ⊓ (f 1 y).piece k ⊓ D (x,y) ≤ (H (twoRecord i k)).piece yes) ∧
    (p ⊓ (f 0 x).piece i ⊓ (f 1 y).piece k ⊓ (D (x,y))ᶜ ≤ ((H (twoRecord i k)).piece yes)ᶜ) := by
  intro i k
  have h (z : Bitslot.{u}) :
      p ⊓ (f 0 x).piece i ⊓ (f 1 y).piece k ⊓ (binaryName (D (x,y))).piece z ≤
        (H (twoRecord i k)).piece z := by
    apply hr (twoRecord x y) (twoRecord i k) z _
      (inf_le_left.trans (inf_le_left.trans inf_le_left)) _ inf_le_right
    intro l
    fin_cases l
    · exact inf_le_left.trans (inf_le_left.trans inf_le_right)
    · exact inf_le_left.trans inf_le_right
  exact ⟨h yes, (h no).trans (le_compl_iff_disjoint_right.2
    ((H (twoRecord i k)).apart (show no ≠ yes from fun h => Bool.false_ne_true
      (congrArg ULift.down h))))⟩

/-- The single refinement q decides the index. Row and column values
remain arbitrary ordinal names. Empty requests are allowed. -/
theorem ask {p : RO θ} (hp : ⊥ < p)
    {H : J → Named (RO θ) 2 b Bitslot.{u}} (hH : Covers a p H)
    (hI : #I ≤ a) (hK : #K ≤ a) (D : I → K → RO θ) :
    ∃ (j : J) (q : Cohen ℵ₀ θ) (f : I → Lab θ b) (g : K → Lab θ b),
      condition q ≤ p ∧ ∀ x y, Trace (condition q) (host (H j)) (f x) (g y) (D x y) := by
  classical
  obtain ⟨i⟩ := (Cardinal.le_def I (Slot a)).mp (hI.trans_eq (mk_ord_toType a).symm)
  obtain ⟨k⟩ := (Cardinal.le_def K (Slot a)).mp (hK.trans_eq (mk_ord_toType a).symm)
  let e := i.prodMap k
  let E := Function.extend e (Function.uncurry D) (fun _ => ⊥)
  have he (x : I) (y : K) : E (i x,k y) = D x y :=
    e.injective.extend_apply _ _ (x,y)
  obtain ⟨j,F,s,hs,hsp,hr⟩ := hH (fun t => binaryName (E (t 0,t 1))) p hp le_rfl
  obtain ⟨q,hq⟩ := below_condition hs
  refine ⟨j,q,fun x => F 0 (i x),fun y => F 1 (k y),hq.trans hsp,fun x y => ?_⟩
  have hq' : Reads (condition q) (H j) (fun t => binaryName (E (t 0,t 1))) F :=
    fun x t z r h => hr x t z r (h.trans hq)
  rw [← he x y]
  exact pairDecisions (D := E) hq' (i x) (k y)

end IU1638
end
#print axioms IU1638.ask
#print axioms IU1638.pairDecisions
