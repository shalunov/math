import MBV.MatrixNames

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 1400000
noncomputable section
universe u

namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name

variable {P V : Type u} [Preorder P]
local notation "B" => PosetRO P
local notation "N" => Name B
variable {G H : BooleanSimpleGraph (PosetRO P) V} {c : PosetRO P}
  {L : V → PSet.{u}} {p : P}

theorem cover_iff_matrix {J : Type u} (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y) :
    BelowBooleanCover L J p ↔ MatrixCover V J p := by
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    intro F q hq
    obtain ⟨r,hr,j,f,hf⟩ := hA F q hq
    exact ⟨r,hr,j,_,to_map hl (z := f) hf.1 hf.2.1 hf.2.2⟩
  · rintro ⟨A,hA⟩
    refine ⟨A,?_⟩
    intro F q hq
    obtain ⟨r,hr,j,_,hf⟩ := hA F q hq
    exact ⟨r,hr,j,hf.to_named hl⟩

theorem full_map (hl : ∀ x y, PSet.Equiv (L x) (L y) → x = y)
    {z : V → N} (h : ∀ q : P, LocalNamedEmbedding L q G H z) :
    MapAt ⊤ G H (fun x i => beq (z x) (check (L i))) := by
  refine to_map hl (z := z) ?_ ?_ ?_
  · intro x q _
    exact (condition_le_iff _ _).1 ((h q).1 x)
  · intro x y he q _
    exact (condition_le_iff _ _).1 ((h q).2.1 x y he)
  · intro x y
    rw [top_inf_eq,top_inf_eq]
    exact graph_dense_equal _ _ (fun q => ⟨q,le_rfl,(h q).2.2 x y⟩)

#print axioms cover_iff_matrix
#print axioms full_map
end MixedBV
end
