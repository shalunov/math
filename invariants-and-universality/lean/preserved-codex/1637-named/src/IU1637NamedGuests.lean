import IU1637NamedCovers

/-! Independently indexed guest and host families, both arbitrary set
names. All comparisons and graph substitutions are local. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
universe u
namespace IU1637.Normal
open Cardinal EastonGround EastonBV EastonBV.Name IU1637Cohen IU1631 IU1632
variable {P : Type u} [Preorder P] {lam κ μ ν : Cardinal.{u}} {b : PosetRO P}
  {M L L' T J A A' : Name (PosetRO P)}

theorem indexed_read (hi : Indexing μ b M L) (he : b ≤ beq L L') :
    ∀ (i : Carrier μ) (k l : Carrier κ),
      b ⊓ tables κ μ L i k l = b ⊓ tables κ μ L' i k l :=
  fun i k l => matrix_congr κ (read_congr he hi.reads i) k l

theorem hit_guest (he : b ≤ beq A A') (h : b ≤ hit lam κ M A) : b ≤ hit lam κ M A' := by
  refine (le_inf le_rfl h).trans ?_
  unfold hit represented
  rw [inf_iSup_eq]
  refine iSup_le fun H => le_iSup_of_le H (le_inf (inf_le_right.trans inf_le_left) ?_)
  rw [← inf_assoc, inf_iSup_eq]
  refine iSup_le fun F => le_iSup_of_le F ?_
  rw [inf_iSup_eq]
  refine iSup_le fun G => le_iSup_of_le G (le_inf (inf_le_right.trans inf_le_left)
    (le_iInf fun i => le_iInf fun j => biimp_on.mpr ?_))
  have hij := (((show (b ⊓ mem H M) ⊓ namedRun lam κ A H F G ≤ namedRun lam κ A H F G
    from inf_le_right).trans inf_le_right).trans (iInf_le _ i)).trans (iInf_le _ j)
  exact (matrix_congr lam (inf_le_left.trans (inf_le_left.trans he)) i j).symm.trans
    (biimp_on.mp hij)

def between (lam κ : Cardinal.{u}) (T M : Name (PosetRO P)) : PosetRO P :=
  ⨅ A, mem A T ⇨ hit lam κ M A

theorem between_iff (hκ : ℵ₀ ≤ κ) (ht : Indexing ν b T J) (hm : Indexing μ b M L) :
    b ≤ between lam κ T M ↔ ∀ i : Carrier ν,
      b ≤ ⨆ j, ⨆ D, ⨆ E, matchesTable (tables lam ν J i) (tables κ μ L j) D E := by
  have hindex (i : Carrier ν) := index_matches (lam := lam) hκ hm (Raw.read J i)
  constructor
  · intro h i
    have hi := (le_inf le_rfl (ht.member i)).trans
      (le_himp_iff.mp (h.trans (iInf_le _ (Raw.read J i))))
    exact ((le_inf le_rfl hi).trans_eq (hindex i)).trans inf_le_right
  · intro h
    refine le_iInf fun A => le_himp_iff.mpr ?_
    rw [ht.exact, inf_iSup_eq]
    refine iSup_le fun i => hit_guest (inf_le_right.trans_eq (beq_symm A (Raw.read J i)))
      (inf_le_left.trans ?_)
    exact ((le_inf le_rfl (h i)).trans_eq (hindex i).symm).trans inf_le_right

/-- Extract both lists on b, before asking whether either covers the other. -/
theorem two_families (hκ : ℵ₀ ≤ κ) (hp : ⊥ < b)
    (ht : b ≤ family lam ν T) (hm : b ≤ family κ μ M) :
    ∃ J L, Indexing ν b T J ∧ Indexing μ b M L ∧
      (∀ i : Carrier ν, b ≤ valid lam (Raw.read J i)) ∧
      (∀ j : Carrier μ, b ≤ valid κ (Raw.read L j)) ∧
      (b ≤ between lam κ T M ↔ ∀ i : Carrier ν,
        b ≤ ⨆ j, ⨆ D, ⨆ E, matchesTable (tables lam ν J i) (tables κ μ L j) D E) := by
  obtain ⟨J,hJ,hv⟩ := family_index hp ht
  obtain ⟨L,hL,hw⟩ := family_index hp hm
  exact ⟨J,L,hJ,hL,hv,hw,between_iff hκ hJ hL⟩

end IU1637.Normal
