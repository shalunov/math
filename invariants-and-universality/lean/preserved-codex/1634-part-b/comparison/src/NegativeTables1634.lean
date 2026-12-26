import BinaryNegative1634
import IU1635Iteration

/-! §16.3.4(b). The exact negative conclusion of §16.3.5 on the
specified product with reals rules out universal decoders. All names,
partitions and checked graph entries use the producer's definitions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1634.Borel
open Cardinal Order IU1631 IU1632 EastonGround EastonBV EastonBV.Name
universe u
variable {κ ν θ : Cardinal.{u}} {P : Type u} [Preorder P]

/-- On a common piece of the two label partitions the cell reads that
specific entry of the named host. -/
theorem fixed_cell {B : Type u} [CompleteBooleanAlgebra B] (H : Color κ → Color κ → B)
    (r t : Index B (Color κ)) (i j : Color κ) :
    r.piece i ⊓ t.piece j ≤ same (cell H r t) (H i j) := by
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr
    (le_iSup_of_le i (le_iSup_of_le j le_rfl)))
  unfold cell
  rw [inf_iSup_eq]
  refine iSup_le fun k => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun l => ?_
  rcases eq_or_ne i k with rfl | hik
  · rcases eq_or_ne j l with rfl | hjl
    · exact inf_le_right.trans inf_le_right
    · exact (le_inf (inf_le_left.trans inf_le_right)
        (inf_le_right.trans (inf_le_left.trans inf_le_right))).trans
          ((t.apart hjl).le_bot.trans bot_le)
  · exact (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_right.trans (inf_le_left.trans inf_le_left))).trans
        ((r.apart hik).le_bot.trans bot_le)

/-- Read the binary host as the W-name of its matrix. This transports
the truth of a representation, including one valid only locally. -/
theorem to_named_representation (H : Color κ → Color κ → PosetRO P)
    (G : Color κ → Color ν → PosetRO P)
    (r : Color κ → Index (PosetRO P) (Color κ)) (t : Color ν → Index (PosetRO P) (Color κ)) :
    (⨅ x, ⨅ y, same (cell H (r x) (t y)) (G x y)) ≤
      IU1635.represents P κ ν G (graphMatrix (ordLabel κ.ord) H) r t := by
  refine le_iInf fun x => le_iInf fun y => le_iInf fun i => le_iInf fun j => le_himp_iff.mpr ?_
  have h1 : (⨅ k, ⨅ l, same (cell H (r k) (t l)) (G k l)) ≤
      same (cell H (r x) (t y)) (G x y) := (iInf_le _ x).trans (iInf_le _ y)
  have h2 := fixed_cell H (r x) (t y) i j
  unfold checkedGraphRead
  rw [ground_graphMatrix_read _ (ordLabel_inj _)]
  refine le_inf (le_himp_iff.mpr ?_) (le_himp_iff.mpr ?_)
  · exact (le_inf (inf_le_left.trans inf_le_right)
      ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
        (le_himp_iff.mp (h1.trans inf_le_right)))).trans (le_himp_iff.mp (h2.trans inf_le_left))
  · exact (le_inf (inf_le_left.trans inf_le_left)
      ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
        (le_himp_iff.mp (h2.trans inf_le_right)))).trans (le_himp_iff.mp (h1.trans inf_le_left))

/-- Even the constant family of κ copies of one host misses a single
guest simultaneously for every choice of names for the labels. -/
theorem tables_no_ordinary (hκ : ℵ₀ ≤ κ) (hθ : κ < θ) (h : IU1635.Tables P κ θ ν) :
    ordinaryRestriction κ ν (PosetRO P) = ⊥ := by
  apply bot_unique
  refine iSup_le fun H => ?_
  obtain ⟨G,hG⟩ := h.2 κ hθ (fun _ => graphMatrix (ordLabel κ.ord) H)
  refine (iInf_le _ G).trans (iSup_le fun r => iSup_le fun t => ?_)
  exact (to_named_representation H G r t).trans_eq (hG (zeroColor hκ) r t)

/-- The ordinary and induced-subtable obstructions, on the exact
κ × ν rectangle and on the whole square. -/
theorem negativeTables (h : IU1635.Negative K2.{u} K3 K1) :
    binaryRestriction K2 K1 (PosetRO (IU1635.WithReals K2.{u} K3 K1)) = ⊥ ∧
    ordinaryRestriction K2 K1 (PosetRO (IU1635.WithReals K2.{u} K3 K1)) = ⊥ ∧
    ordinaryRestriction K2 K2 (PosetRO (IU1635.WithReals K2.{u} K3 K1)) = ⊥ ∧
    binaryRestriction K2 K2 (PosetRO (IU1635.WithReals K2.{u} K3 K1)) = ⊥ := by
  have hr := tables_no_ordinary inf2 (lt_succ K2) h.2.1
  have hs := bot_unique ((square_to_ordinary
    (PosetRO (IU1635.WithReals K2.{u} K3 K1)) (le_succ K1)).trans_eq hr)
  exact ⟨(restriction_eq (PosetRO (IU1635.WithReals K2.{u} K3 K1)) inf2 (le_succ K1)).symm.trans hr,hr,hs,
    (restriction_eq (PosetRO (IU1635.WithReals K2.{u} K3 K1)) inf2 le_rfl).symm.trans hs⟩

/-- Arbitrary real inputs and unrestricted binary outputs already fail
on the smaller rectangle. The last coordinate is the full abstract
real-valued square obstruction. -/
theorem negativeReals (h : IU1635.Negative K2.{u} K3 K1)
    (hp : Power (PosetRO (IU1635.WithReals K2.{u} K3 K1)) ℵ₀ K2) :
    realBinaryTruth K2 K1 (PosetRO (IU1635.WithReals K2.{u} K3 K1)) = ⊥ ∧
    realBinaryTruth K2 K2 (PosetRO (IU1635.WithReals K2.{u} K3 K1)) = ⊥ ∧
    abstractTruth K2 (PosetRO (IU1635.WithReals K2.{u} K3 K1)) = ⊥ := by
  obtain ⟨_,hr,hs,_⟩ := negativeTables h
  have hrect := bot_unique ((realBinary_to_ordinary K1 inf2 hp).trans_eq hr)
  have hsquare := bot_unique ((realBinary_to_ordinary K2 inf2 hp).trans_eq hs)
  exact ⟨hrect,hsquare,
    bot_unique ((realBinary_of_abstract K2 (PosetRO (IU1635.WithReals K2.{u} K3 K1))).trans_eq hsquare)⟩

end IU1634.Borel
#print axioms IU1634.Borel.tables_no_ordinary
#print axioms IU1634.Borel.negativeTables
#print axioms IU1634.Borel.negativeReals
