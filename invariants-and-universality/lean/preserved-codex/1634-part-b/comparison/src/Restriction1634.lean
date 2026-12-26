import Cohen1634
import BorelDefs1634

/-! §16.3.4(b). The obstruction on κ × ν also obstructs a real-valued
universal square when the names of reals can be enumerated by κ.
One binary host is chosen before the guest. The two host-coordinate
maps are forced injective, with a distinct tag for each argument. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631 IU1632 EastonGround
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {ν κ : Cardinal.{u}}

/-- An entry of the binary host at a pair of ordinal names. -/
def cell (H : Color κ → Color κ → B) (x y : Index B (Color κ)) : B :=
  ⨆ i, ⨆ j, (x.piece i ⊓ y.piece j) ⊓ H i j

/-- Distinct arguments receive names with disjoint index values. -/
def separated {I : Type u} (f : I → Index B (Color κ)) : B :=
  ⨅ i, ⨅ j, ⨅ _ : i ≠ j, ((f i).agree (f j))ᶜ

def receives (H : Color κ → Color κ → B) (a : Color κ → Color ν → B) : B :=
  ⨆ f : Color κ → Index B (Color κ), ⨆ g : Color ν → Index B (Color κ),
    (separated f ⊓ separated g) ⊓ ⨅ i, ⨅ j, same (cell H (f i) (g j)) (a i j)

/-- Existence of a single binary square of side κ containing every
binary κ × ν table as a subtable, with full Boolean names on both sides. -/
def binaryRestriction (κ ν : Cardinal.{u}) (B : Type u) [CompleteBooleanAlgebra B] : B :=
  ⨆ H : Color κ → Color κ → B, ⨅ a : Color κ → Color ν → B, receives H a

theorem pure_away (B : Type u) [CompleteBooleanAlgebra B]
    {i j : Color κ} (h : i ≠ j) : (pureColor B i).piece j = ⊥ := by
  have e := ((pureColor B i).apart h).le_bot
  rw [pureColor_at,top_inf_eq] at e
  exact bot_unique e

theorem pure_separated {I : Type u} (B : Type u) [CompleteBooleanAlgebra B]
    {f : I → Color κ} (h : Function.Injective f) :
    separated (fun i => pureColor B (f i)) = ⊤ := by
  refine top_unique (le_iInf fun i => le_iInf fun j => le_iInf fun hij => ?_)
  have he : (pureColor B (f i)).agree (pureColor B (f j)) = ⊥ := by
    apply bot_unique
    refine iSup_le fun k => ?_
    rcases eq_or_ne (f i) k with rfl | hn
    · exact inf_le_right.trans (pure_away B (fun e => hij (h e.symm))).le
    · exact inf_le_left.trans (pure_away B hn).le
  rw [he,compl_bot]

theorem cell_pure (H : Color κ → Color κ → B) (i j : Color κ) :
    cell H (pureColor B i) (pureColor B j) = H i j := by
  refine le_antisymm (iSup_le fun x => iSup_le fun y => ?_)
    (le_iSup_of_le i (le_iSup_of_le j ?_))
  · rcases eq_or_ne i x with rfl | hx
    · rcases eq_or_ne j y with rfl | hy
      · exact inf_le_right
      · exact inf_le_left.trans (inf_le_right.trans ((pure_away B hy).le.trans bot_le))
    · exact inf_le_left.trans (inf_le_left.trans ((pure_away B hx).le.trans bot_le))
  · rw [pureColor_at,pureColor_at,inf_idem,top_inf_eq]

/-- A single host covers all guests. Ordinal tags allow repetitions
in both abstract real labellings, even on every proper Boolean piece. -/
theorem abstract_restriction (hκ : ℵ₀ ≤ κ) (hνκ : ν ≤ κ) (hsize : #(RealName B) ≤ κ) :
    abstractTruth κ B ≤ binaryRestriction κ ν B := by
  classical
  have : Nonempty (Color κ) := colorNonempty hκ
  obtain ⟨d⟩ := (Cardinal.le_def (Color ν) (Color κ)).mp
    ((mk_ord_toType ν).trans_le (hνκ.trans_eq (mk_ord_toType κ).symm))
  have htag : #(Color κ × RealName B) ≤ #(Color κ) := by
    rw [mk_prod,lift_id,lift_id,mk_ord_toType]
    exact (mul_le_mul' le_rfl hsize).trans_eq (mul_eq_self hκ)
  obtain ⟨tag⟩ := (Cardinal.le_def _ _).mp htag
  let read (i : Color κ) := (Function.invFun tag i).2
  have hread (i : Color κ) (x : RealName B) : read (tag (i,x)) = x := by
    unfold read
    rw [Function.leftInverse_invFun tag.injective (i,x)]
  refine iSup_le fun F => ?_
  let H (i j : Color κ) := F (read i) (read j) 0
  refine le_iSup_of_le H (le_iInf fun a => ?_)
  let b (i k : Color κ) (_ : ℕ) := Function.extend d (a i) (fun _ => ⊥) k
  have hb (i : Color κ) (j : Color ν) : b i (d j) 0 = a i j :=
    d.injective.extend_apply _ _ _
  refine (inf_le_right.trans (iInf_le _ b)).trans ?_
  refine iSup_le fun f => iSup_le fun g => ?_
  let r (i : Color κ) := tag (i,f i)
  let s (j : Color ν) := tag (d j,g (d j))
  have hr : Function.Injective r := fun _ _ e => (Prod.mk.inj (tag.injective e)).1
  have hs : Function.Injective s := fun _ _ e => d.injective (Prod.mk.inj (tag.injective e)).1
  refine le_iSup_of_le (fun i => pureColor B (r i))
    (le_iSup_of_le (fun j => pureColor B (s j))
      (le_inf (le_inf (le_top.trans (pure_separated B hr).ge)
        (le_top.trans (pure_separated B hs).ge)) (le_iInf fun i => le_iInf fun j => ?_)))
  rw [cell_pure, show H (r i) (s j) = F (f i) (g (d j)) 0 by simp only [H,r,s,hread],
    ← hb i j]
  exact ((iInf_le _ i).trans (iInf_le _ (d j))).trans (iInf_le _ 0)

/-- Specialization at the actual Cohen ending. The same §16.3.1
partition count bounds the entire set of Boolean real names. -/
theorem add_restriction (hκ : ℵ₀ ≤ κ) (hνκ : ν ≤ κ) (hp : κ ^ ℵ₀ = κ) :
    abstractTruth κ (PosetRO (Add κ)) ≤ binaryRestriction κ ν (PosetRO (Add κ)) := by
  apply abstract_restriction hκ hνκ
  unfold RealName
  rw [mk_arrow,lift_uzero,mk_nat,lift_aleph0]
  exact (power_le_power_right (add_transfer hκ hp).size).trans_eq hp

end IU1634.Borel
#print axioms IU1634.Borel.abstract_restriction
#print axioms IU1634.Borel.add_restriction
