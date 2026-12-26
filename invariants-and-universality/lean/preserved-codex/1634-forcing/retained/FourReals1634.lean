import FaceRead1634
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Four real arguments in the actual M₃ algebra. A single decoder works
even for a target that is functional only on the indicated region. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.FaceRead
open Cardinal Order EastonGround IU1631 IU1632 IU1634.Borel

abbrev Reals4 (B : Type) := Fin 4 → RealName B

def universal4 {B : Type} [CompleteBooleanAlgebra B] (D : MapN B 4) : Prop :=
  Local ⊤ D ∧
  ∀ (A : MapN B 4) (p : B), Local p A →
    ∃ L : Fin 4 → MapN B 3, (∀ i, Local ⊤ (L i)) ∧
      ∀ x : Reals4 B, p ≤ equal (D (fun i => L i (i.removeNth x))) (A x)

abbrev World := PosetRO M3.{0}

theorem world_nontrivial : Nontrivial World := by
  let t := Classical.arbitrary M3.{0}
  exact ⟨⟨condition t,⊥,fun e => roSet_bot t ((condition_le_iff _ _).mp e.le)⟩⟩

/-- The ordinal W-name and the real decoder are obtained from the same
four-dimensional output table F. The two rosters have different jobs.
The distinct Cohen reals encode the labels, while a covering list of
all reals represents the arguments and the arbitrary target values. -/
theorem four_real (hCH : (2 : Cardinal.{0}) ^ ℵ₀ = K1) :
    ∃ (D : EastonBV.Name World) (F : MapN World 4),
      Four.coversTruth K3 (1 : Cardinal.{0}).ord D = ⊤ ∧ universal4 F := by
  let _ := world_nontrivial
  have hpow := (m3FromCH hCH).continuum
  obtain ⟨r,q,hq⟩ := power_enumerates inf3 hpow
  choose Q hQ using fun x => selected r x (q x) (hq x)
  obtain ⟨s,hs⟩ := productSeparated M2 K3.{0}
  obtain ⟨F,hF⟩ := productFaces inf3 (lowPowers hCH).2.2 (fourFaces hCH).2.2
  obtain ⟨D,hD⟩ := namedFaces inf3 F hF
  let out (z : Fin 4 → C K3.{0}) := blend (F z) r
  refine ⟨D,read s out,hD,read_local s out,?_⟩
  intro A p hA
  let a (t : Fin 4 → C K3.{0}) := A (fun i => r (t i))
  obtain ⟨L,hL⟩ := hF (fun t => q (a t))
  let lab (i : Fin 4) (u : Fin 3 → C K3.{0}) := blend (L i u) s
  refine ⟨fun i => read r (lab i),fun i => read_local r _,fun x => ?_⟩
  refine finitePieces (fun i => Q (x i)) fun t b hb ht => ?_
  have hslot (i : Fin 4) : b ≤ slot r (x i) (t i) := (ht i).trans_eq (hQ _ _)
  have ha : b ≤ equal (a t) (A x) :=
    hA _ _ b hb fun i => eq_rev ((hslot i).trans inf_le_left)
  let y (i : Fin 4) := read r (lab i) (i.removeNth x)
  have hy (i : Fin 4) : b ≤ equal (y i) (lab i (i.removeNth t)) :=
    read_at r (lab i) _ _ (fun j => hslot (i.succAbove j))
  refine finitePieces (fun i => L i (i.removeNth t)) fun z c hc hz => ?_
  have hread : c ≤ equal (read s out y) (out z) :=
    read_at s out y z fun i => (eq_trans (hc.trans (hy i))
      ((hz i).trans (blend_at (L i (i.removeNth t)) s (z i)))).trans (separated s hs _ _)
  refine eq_trans hread (eq_trans ?_ (hc.trans ha))
  rw [← inf_top_eq c, ← (F z).total, inf_iSup_eq]
  exact iSup_le fun k => eq_trans (inf_le_right.trans (blend_at (F z) r k))
    (eq_rev ((hL t z c hz k).trans (hq (a t) k)))

/-- Literal graphs of the four projections on real names. -/
theorem four_tuples {B : Type} (L : Fin 4 → MapN B 3) (x : Reals4 B) :
    (fun i : Fin 4 => L i (i.removeNth x)) =
      ![L 0 ![x 1,x 2,x 3], L 1 ![x 0,x 2,x 3],
        L 2 ![x 0,x 1,x 3], L 3 ![x 0,x 1,x 2]] := by
  funext i
  fin_cases i <;> apply congrArg (L _) <;> funext j <;> fin_cases j <;> rfl

end IU1634.FaceRead
