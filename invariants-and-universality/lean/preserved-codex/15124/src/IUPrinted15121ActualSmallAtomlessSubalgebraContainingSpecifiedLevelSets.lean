import Mathlib.Order.BooleanSubalgebra
import Mathlib.Order.Atoms
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! A genuine small atomless Boolean subalgebra of the same ambient
Boolean algebra, containing every prescribed level set. The ω-stage
construction works at every infinite κ, with no regularity assumption. -/

open scoped Cardinal

namespace InvariantsUniversality.ResidualDetector

universe u
noncomputable section

variable {B : Type u} [BooleanAlgebra B]

private abbrev SmallAtomlessStepCode (S : Set B) :=
  ULift.{u} Bool ⊕ ((ULift.{u} (Fin 3) × S) ⊕ (ULift.{u} Bool × (S × S)))

private def smallAtomlessStepRead (split : B→B) (S : Set B) : SmallAtomlessStepCode S → B
  | .inl b => if b.down then ⊤ else ⊥
  | .inr (.inl (i,x)) => if i.down=0 then x.val else if i.down=1 then x.valᶜ else split x.val
  | .inr (.inr (b,x,y)) => if b.down then x.val ⊔ y.val else x.val ⊓ y.val

private def smallAtomlessStep (split : B→B) (S : Set B) : Set B :=
  Set.range (smallAtomlessStepRead split S)

private theorem smallAtomlessStep_keep (split : B→B) (S : Set B) : S ⊆ smallAtomlessStep split S :=
  fun x hx => ⟨.inr (.inl (ULift.up 0,⟨x,hx⟩)),rfl⟩

private theorem smallAtomlessStep_bot (split : B→B) (S : Set B) : ⊥ ∈ smallAtomlessStep split S :=
  ⟨.inl (ULift.up false),rfl⟩

private theorem smallAtomlessStep_split (split : B→B) (S : Set B) {x : B} (hx : x∈S) :
    split x ∈ smallAtomlessStep split S :=
  ⟨.inr (.inl (ULift.up 2,⟨x,hx⟩)),rfl⟩

private theorem smallAtomlessStep_compl (split : B→B) (S : Set B) {x : B} (hx : x∈S) :
    xᶜ ∈ smallAtomlessStep split S :=
  ⟨.inr (.inl (ULift.up 1,⟨x,hx⟩)),rfl⟩

private theorem smallAtomlessStep_sup (split : B→B) (S : Set B)
    {x y : B} (hx : x∈S) (hy : y∈S) : x⊔y ∈ smallAtomlessStep split S :=
  ⟨.inr (.inr (ULift.up true,⟨x,hx⟩,⟨y,hy⟩)),rfl⟩

private theorem smallAtomlessStep_inf (split : B→B) (S : Set B)
    {x y : B} (hx : x∈S) (hy : y∈S) : x⊓y ∈ smallAtomlessStep split S :=
  ⟨.inr (.inr (ULift.up false,⟨x,hx⟩,⟨y,hy⟩)),rfl⟩

private theorem smallAtomlessStep_bound (split : B→B) (S : Set B)
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hS : #(S : Type u)≤κ) :
    #(smallAtomlessStep split S : Type u) ≤ κ := by
  apply Cardinal.mk_range_le.trans
  change #(SmallAtomlessStepCode S) ≤ κ
  simp only [Cardinal.mk_sum,Cardinal.mk_prod,Cardinal.lift_id]
  have hb : #(ULift.{u} Bool) ≤ κ := (Cardinal.lt_aleph0_of_finite _).le.trans hκ
  have h3 : #(ULift.{u} (Fin 3)) ≤ κ := (Cardinal.lt_aleph0_of_finite _).le.trans hκ
  exact Cardinal.add_le_of_le hκ hb (Cardinal.add_le_of_le hκ (Cardinal.mul_le_of_le hκ h3 hS)
    (Cardinal.mul_le_of_le hκ hb (Cardinal.mul_le_of_le hκ hS hS)))

private def smallAtomlessStage (split : B→B) (S : Set B) : ℕ→Set B
  | 0 => S
  | n+1 => smallAtomlessStep split (smallAtomlessStage split S n)

private theorem smallAtomlessStage_mono (split : B→B) (S : Set B) :
    Monotone (smallAtomlessStage split S) :=
  monotone_nat_of_le_succ (fun n => smallAtomlessStep_keep split (smallAtomlessStage split S n))

private theorem smallAtomlessStage_bound (split : B→B) (S : Set B)
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) (hS : #(S : Type u) ≤ κ) (n : ℕ) :
    #(smallAtomlessStage split S n : Type u) ≤ κ := by
  induction n with
  | zero => exact hS
  | succ n ih => exact smallAtomlessStep_bound split (smallAtomlessStage split S n) κ hκ ih

private def atomlessStageCarrier (split : B→B) (S : Set B) : Set B :=
  {b | ∃ n,b ∈ smallAtomlessStage split S n}

private def smallAtomlessBooleanSubalgebra (split : B→B) (S : Set B) : BooleanSubalgebra B where
  toSublattice :=
    { carrier := atomlessStageCarrier split S
      supClosed' := by
        rintro a ⟨m,ha⟩ b ⟨n,hb⟩
        have hm := smallAtomlessStage_mono split S
        exact ⟨max m n+1,smallAtomlessStep_sup split _ (hm (le_max_left _ _) ha) (hm (le_max_right _ _) hb)⟩
      infClosed' := by
        rintro a ⟨m,ha⟩ b ⟨n,hb⟩
        have hm := smallAtomlessStage_mono split S
        exact ⟨max m n+1,smallAtomlessStep_inf split _ (hm (le_max_left _ _) ha) (hm (le_max_right _ _) hb)⟩ }
  compl_mem' := by
    rintro a ⟨n,ha⟩
    exact ⟨n+1,smallAtomlessStep_compl split _ ha⟩
  bot_mem' := ⟨1,smallAtomlessStep_bot split S⟩

private theorem smallAtomlessBooleanSubalgebra_bound (split : B→B) (S : Set B)
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0≤κ) (hS : #(S : Type u)≤κ) :
    #(smallAtomlessBooleanSubalgebra split S : Type u) ≤ κ := by
  classical
  let W (n : ULift.{u} ℕ) := (smallAtomlessStage split S n.down : Type u)
  let G := smallAtomlessBooleanSubalgebra split S
  let f (a : G) : Σ n,W n :=
    ⟨ULift.up (Classical.choose a.property),
      ⟨a.val,Classical.choose_spec a.property⟩⟩
  have hf : Function.Injective f :=
    fun a b h => Subtype.ext (congrArg (fun w : Σ n,W n => w.2.val) h)
  calc
    #G ≤ #(Σ n,W n) := Cardinal.mk_le_of_injective hf
    _ = Cardinal.sum (fun n=>#(W n)) := Cardinal.mk_sigma W
    _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ=>κ) :=
      Cardinal.sum_le_sum _ _ (fun n=>smallAtomlessStage_bound split S κ hκ hS n.down)
    _ = #(ULift.{u} ℕ) * κ := Cardinal.sum_const' _ _
    _ ≤ κ := Cardinal.mul_le_of_le hκ (by simpa only [Cardinal.mk_uLift,Cardinal.mk_nat,
      Cardinal.lift_aleph0] using hκ) le_rfl

/-- Actual inclusion in the unchanged Boolean carrier. In particular
the contained level sets are read by the inclusion, not via a replacement
ambient BA. -/
theorem actualSmallAtomlessBooleanSubalgebraContaining [Nontrivial B]
    (hB : ∀ b:B,¬ IsAtom b) (S : Set B) (κ : Cardinal.{u})
    (hκ : Cardinal.aleph0≤κ) (hS : #(S : Type u)≤κ) :
    ∃ (D : Type u) (bd : BooleanAlgebra D) (_nd : Nontrivial D),
      let _ : BooleanAlgebra D := bd
      (∀ d:D,¬ IsAtom d) ∧ #D ≤ κ ∧
        ∃ j : BoundedLatticeHom D B, Function.Injective j ∧ S ⊆ Set.range j := by
  classical
  have hChoose (b : B) (hb : b≠⊥) : ∃ c : B,c<b ∧ c≠⊥ := by
    by_contra hn
    apply hB b
    refine ⟨hb,?_⟩
    intro c hc
    by_contra hc0
    exact hn ⟨c,hc,hc0⟩
  let split (b : B) := if hb : b≠⊥ then Classical.choose (hChoose b hb) else ⊥
  have hSplit (b : B) (hb : b≠⊥) : split b < b ∧ split b ≠ ⊥ := by
    simp only [split,dite_eq_left hb]
    exact Classical.choose_spec (hChoose b hb)
  let G := smallAtomlessBooleanSubalgebra split S
  have hGNontriv : Nontrivial G :=
    ⟨⟨⊥,⊤,fun h=>bot_ne_top (congrArg (fun a : G=>a.val) h)⟩⟩
  refine ⟨G,inferInstance,hGNontriv,?_,smallAtomlessBooleanSubalgebra_bound split S κ hκ hS,
    G.subtype,G.subtype_injective,?_⟩
  · intro a ha
    have ha0 : a.val≠⊥ := fun h=>ha.ne_bot (Subtype.ext h)
    obtain ⟨n,hn⟩ := a.property
    let y : G := ⟨split a.val,⟨n+1,smallAtomlessStep_split split _ hn⟩⟩
    exact (hSplit a.val ha0).2 (congrArg (fun e : G=>e.val) (ha.2 y (hSplit a.val ha0).1))
  · intro x hx
    exact ⟨⟨x,⟨0,hx⟩⟩,rfl⟩

end
end InvariantsUniversality.ResidualDetector
