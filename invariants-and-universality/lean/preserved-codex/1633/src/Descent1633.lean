import RealCount1633
import Names1633

/-! §16.3.3, reverse implication. Read one bit at a time with the same
test and a single bundled label at each original key. The resulting
ordinal-valued decoder is a W-name on the original system. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace IU1633
open Cardinal IU1631 IU1632 EastonBV EastonBV.Name
universe u
variable {B E I : Type u} {κ : Cardinal.{u}}
  {X : I → Type u} {π : ∀ i, E → X i} {T : Test B I}

/-- A fixed real-valued decoder associated to a completely arbitrary
binary test. Every bit uses the same projections. -/
def readRows (T : Test B I) (t : I → RealName B) : RealName B :=
  fun n => T (fun i => row (t i) n)

theorem readRows_universal (hu : Universal π T) (a : E → RealName B) :
    ∃ f : ∀ i, X i → RealName B, ∀ x, a x = readRows T (fun i => f i (π i x)) := by
  choose g hg using fun n : ℕ => hu (fun x => a x n)
  refine ⟨fun i z => bundle (fun n => g n i z), fun x => funext fun n => ?_⟩
  simp only [readRows, row_bundle]
  exact hg n x

variable [CompleteBooleanAlgebra B]

/-- Interpret the name for an ordinal as a name for a real using the
specified family of generically distinct reals. -/
def realOfColor (r : Color κ → RealName B) (a : Index B (Color κ)) : RealName B :=
  Names.paste r a

theorem realOfColor_at (r : Color κ → RealName B) (a : Index B (Color κ))
    (i : Color κ) {p : B} (hp : p ≤ a.piece i) :
    Agree p (realOfColor r a) (r i) :=
  Names.paste_at r a i hp

theorem realOfColor_injective {r : Color κ → RealName B}
    (hr : ∀ i j, i ≠ j → ∀ p, Agree p (r i) (r j) → p = ⊥) :
    Function.Injective (realOfColor r) := by
  intro a b he
  apply partition_rigid
  intro i
  calc
    a.piece i = ⨆ j, a.piece i ⊓ b.piece j := by rw [← inf_iSup_eq, b.total, inf_top_eq]
    _ ≤ b.piece i := by
      refine iSup_le fun j => ?_
      rcases eq_or_ne i j with rfl | ne
      · exact inf_le_right
      · apply le_trans _ (bot_le : (⊥ : B) ≤ b.piece i)
        apply le_of_eq
        apply hr i j ne
        intro n
        rw [← realOfColor_at r a i inf_le_left n, he, realOfColor_at r b j inf_le_right n]

/-- Coding the bundled labels by checked ordinals leaves arbitrary
partition names as the possible outputs. -/
theorem decodePartitions (hκ : ℵ₀ ≤ κ) (hl : Lower B κ) (hu : Universal π T)
    (hsize : #(RealName B) ≤ κ) :
    ∃ F : (I → Color κ) → Index B (Color κ),
      ∀ a : E → Index B (Color κ), ∃ f : ∀ i, X i → Color κ,
        ∀ x, a x = F (fun i => f i (π i x)) := by
  have : Nonempty (Index B (Color κ)) := ⟨pureColor B (zeroColor hκ)⟩
  obtain ⟨r,hr⟩ := hl
  obtain ⟨code⟩ := (Cardinal.le_def _ _).mp (hsize.trans_eq (mk_ord_toType κ).symm)
  let lift := Function.invFun code
  let decode := Function.invFun (realOfColor r)
  have hcode : ∀ x, lift (code x) = x := Function.leftInverse_invFun code.injective
  have hdecode : ∀ a, decode (realOfColor r a) = a :=
    Function.leftInverse_invFun (realOfColor_injective hr)
  refine ⟨fun t => decode (readRows T (fun i => lift (t i))), fun a => ?_⟩
  obtain ⟨g,hg⟩ := readRows_universal hu (fun x => realOfColor r (a x))
  refine ⟨fun i z => code (g i z), fun x => ?_⟩
  simp only [hcode]
  exact ((congrArg decode (hg x).symm).trans (hdecode (a x))).symm

variable [Nonempty I]

/-- The list is fixed before the W-name for the target. Interpolation
supplies an actual graph, total and functional on all new tuples. -/
theorem namedSingleton (hκ : ℵ₀ ≤ κ) (hl : Lower B κ) (hu : Universal π T)
    (hsize : #(RealName B) ≤ κ) :
    ∃ L : Name B, (pattern π).coversTruth κ (1 : Cardinal.{u}).ord L = ⊤ := by
  obtain ⟨F,hF⟩ := decodePartitions hκ hl hu hsize
  let d := zeroColor hκ
  let τ := (1 : Cardinal.{u}).ord
  have hj : Nonempty τ.ToType := mk_ne_zero_iff.mp (by
    rw [mk_toType]
    exact (card_ord _).trans_ne one_ne_zero)
  let j := hj.some
  let D := fun _ : τ.ToType × (pattern π).decoder => interpolate d F
  refine ⟨graph D, top_unique (le_inf ?_ (le_iInf fun A => le_himp_iff.mpr ?_))⟩
  · refine le_inf (Raw.family_graph D).1.ge (le_iInf fun k => le_iInf fun l => ?_)
    exact (interpolate_typed d F _ (graph_read D (k,l))).ge
  · rw [top_inf_eq]
    let p := typed (pattern π).Entry κ A
    have ha : p ≤ typed (pattern π).Entry κ A := le_rfl
    obtain ⟨f,hf⟩ := hF (fun x => array d ha ⟨PUnit.unit,x⟩)
    let g : (pattern π).Labels κ := fun z => f z.1 z.2
    refine le_iSup_of_le j (le_iSup_of_le (groundArray B g)
      (le_inf (le_top.trans (groundArray_typed B g).ge) (le_iInf ?_)))
    rintro ⟨⟨⟩,x⟩
    let t := fun i => f i (π i x)
    have hout : p ≤ beq (denote (F t)) (Raw.read A (⟨PUnit.unit,x⟩ : (pattern π).Entry)) := by
      have hx := array_at d ha ⟨PUnit.unit,x⟩
      rw [hf x, beq_symm] at hx
      exact hx
    have hdec := (graph_read D (j,PUnit.unit)).ge.trans_eq (beq_symm _ _)
    exact transport (le_top.trans hdec)
      (fun i => le_top.trans ((groundArray_read B g ⟨i,π i x⟩).ge.trans_eq (beq_symm _ _)))
      hout (le_top.trans (interpolate_ground d F t).ge)

/-- The density and ccc branch of §16.3.1 applies with the identical
system of checked keys, sites and projections. No complexity bound is used. -/
theorem descent [Nontrivial B] (hκ : ℵ₀ ≤ κ) (hp : κ ^ ℵ₀ = κ)
    (hc : CCC B) (hd : DensityLE B κ) (hl : Lower B κ) (hu : Universal π T) :
    (pattern π).ground κ (1 : Cardinal.{u}).ord := by
  have tr := (((exactTransfer κ hκ).1 B).2.2 hd).2 hc hp
  obtain ⟨L,hL⟩ := namedSingleton hκ hl hu (realNameBound hp tr.size)
  exact (tr.systems (pattern π)).descend _ ⊤ bot_lt_top L hL.ge

end IU1633
end

#print axioms IU1633.readRows_universal
#print axioms IU1633.realOfColor_at
#print axioms IU1633.realOfColor_injective
#print axioms IU1633.decodePartitions
#print axioms IU1633.namedSingleton
#print axioms IU1633.descent
