import Cohen1634
import BorelDefs1634

/-! Abstract real-valued universality after the alternative Cohen ending.
The ground rule acts on the indices of Boolean real names. Its extension
is defined on all real pairs and respects equality on every Boolean piece. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal IU1631 IU1637Cohen EastonGround
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {κ : Cardinal.{u}}

private theorem equal_self (x : RealName B) : equal x x = ⊤ :=
  top_unique <| le_iInf fun _ => le_inf (le_himp_iff.mpr inf_le_right)
    (le_himp_iff.mpr inf_le_right)

private theorem equal_flip (x y : RealName B) : equal x y = equal y x :=
  iInf_congr fun _ => inf_comm _ _

private theorem equal_triangle (x y z : RealName B) :
    equal x y ⊓ equal x z ≤ equal y z := by
  refine le_iInf fun n => ?_
  have hy : equal x y ≤ same (x n) (y n) := iInf_le _ n
  have hz : equal x z ≤ same (x n) (z n) := iInf_le _ n
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (le_himp_iff.mp (hy.trans inf_le_right)))).trans (le_himp_iff.mp (hz.trans inf_le_left))
  · exact (le_inf (inf_le_left.trans inf_le_left)
      ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
        (le_himp_iff.mp (hz.trans inf_le_right)))).trans (le_himp_iff.mp (hy.trans inf_le_left))

/-- Give the indexed answer wherever each input agrees locally with
one of the selected reals. At every other point the bit is zero. -/
def extendSquare (r : Color κ → RealName B) (D : Color κ → Color κ → RealName B) :
    Decoder B := fun x y n => ⨆ i, ⨆ j, (equal x (r i) ⊓ equal y (r j)) ⊓ D i j n

theorem extendSquare_respects (r : Color κ → RealName B)
    (D : Color κ → Color κ → RealName B) : respects (extendSquare r D) = ⊤ := by
  have one (x x' y y' : RealName B) (n : ℕ) :
      equal x x' ⊓ equal y y' ≤ (extendSquare r D x y n ⇨ extendSquare r D x' y' n) := by
    apply le_himp_iff.mpr
    unfold extendSquare
    rw [inf_iSup_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => le_iSup_of_le i (le_iSup_of_le j
      (le_inf (le_inf ?_ ?_) (inf_le_right.trans inf_le_right)))
    · exact (le_inf (inf_le_left.trans inf_le_left)
        (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans (equal_triangle _ _ _)
    · exact (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans (equal_triangle _ _ _)
  refine top_unique (le_iInf fun x => le_iInf fun x' => le_iInf fun y => le_iInf fun y' =>
    le_himp_iff.mpr (le_iInf fun n => le_inf (inf_le_right.trans (one x x' y y' n)) ?_))
  rw [equal_flip x x',equal_flip y y']
  exact inf_le_right.trans (one x' x y' y n)

theorem extendSquare_at (r : Color κ → RealName B)
    (hr : ∀ i j, i ≠ j → equal (r i) (r j) = ⊥)
    (D : Color κ → Color κ → RealName B) (i j : Color κ) :
    extendSquare r D (r i) (r j) = D i j := by
  funext n
  refine le_antisymm (iSup_le fun a => iSup_le fun b => ?_)
    (le_iSup_of_le i (le_iSup_of_le j ?_))
  · by_cases hi : i = a
    · subst a
      by_cases hj : j = b
      · subst b
        exact inf_le_right
      · exact inf_le_left.trans (inf_le_right.trans ((hr j b hj).le.trans bot_le))
    · exact inf_le_left.trans (inf_le_left.trans ((hr i a hi).le.trans bot_le))
  · rw [equal_self, equal_self, inf_idem, top_inf_eq]

/-- The ground rule may have arbitrary labels. The κ Cohen reals label
its inputs, while its outputs enumerate every Boolean real name. -/
theorem add_abstract (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    (hground : ∃ F : Color κ → Color κ → Color κ,
      ∀ a : Color κ → Color κ → Color κ,
        ∃ f g : Color κ → Color κ, ∀ i j, a i j = F (f i) (g j)) :
    abstractTruth κ (PosetRO (Add κ)) = ⊤ := by
  let A := PosetRO (Add κ)
  have hcount : #(RealName A) ≤ #(Color κ) := by
    rw [show #(RealName A) = #(ℕ → A) from rfl, mk_arrow, lift_uzero, mk_nat, lift_aleph0,
      mk_ord_toType]
    exact (power_le_power_right (add_transfer hκ hp).size).trans_eq hp
  obtain ⟨c⟩ := (Cardinal.le_def _ _).mp hcount
  let enum := Function.invFun c
  have henum : ∀ x, enum (c x) = x := Function.leftInverse_invFun c.injective
  have hN : #(ULift.{u} ℕ) = #(Color (ℵ₀ : Cardinal.{u})) := by
    rw [mk_uLift, mk_nat, lift_aleph0, mk_ord_toType]
  obtain ⟨e⟩ := Cardinal.eq.mp hN
  let r (i : Color κ) (n : ℕ) := bit ℵ₀ (i,e ⟨n⟩)
  have hr (i j : Color κ) (hij : i ≠ j) : equal (r i) (r j) = ⊥ := by
    refine bot_unique (le_trans ?_ (add_distinct i j hij).le)
    refine le_iInf fun n => ?_
    obtain ⟨⟨m⟩,rfl⟩ := e.surjective n
    exact iInf_le (fun k => same (r i k) (r j k)) m
  obtain ⟨F,hF⟩ := hground
  let D (i j : Color κ) := enum (F i j)
  refine top_unique (le_iSup_of_le (extendSquare r D)
    (le_inf (extendSquare_respects r D).ge (le_iInf fun a => ?_)))
  obtain ⟨f,g,hfg⟩ := hF (fun i j => c (a i j))
  refine le_iSup_of_le (r ∘ f) (le_iSup_of_le (r ∘ g)
    (le_iInf fun i => le_iInf fun j => ?_))
  simp only [Function.comp_apply,extendSquare_at r hr,D,← hfg i j,henum, equal_self,le_refl]

end IU1634.Borel
end
