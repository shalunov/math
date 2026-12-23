module
public import OrdinalFanRootExact
public import WholeStarCatalogueExact

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.WholeStar.OrdinalFans
noncomputable section
variable {μ : Cardinal.{u}} {S T : Set (Pos μ)}
open Ordinal

theorem iso_child (e : graph S ≃g graph T) {x y : V S} (h : child S x y) :
    child T (e x) (e y) := by
  have aux : ∀ (n : ℕ) (x y : V S), rank S x = n → child S x y → child T (e x) (e y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y hn h
      have eh : (graph T).Adj (e x) (e y) := e.toHom.map_adj (show (graph S).Adj x y from Or.inl h)
      rcases eh with h₁|h₁
      · exact h₁
      · rcases x with ⟨l,hl⟩
        cases l with
        | nil =>
          have hroot : (⟨[],hl⟩ : V S) = root S := Subtype.ext rfl
          have hBad : e ⟨[],hl⟩ = root T := hroot ▸ iso_root e
          have hh := child_rank T h₁
          rw [hBad] at hh
          change 0 = _ at hh
          omega
        | cons a k =>
          let z : V S := ⟨k,valid_tail S hl⟩
          have hz : child S z ⟨a::k,hl⟩ := ⟨a,rfl⟩
          have hr := child_rank S hz
          have hZ := ih (rank S z) (by omega) z ⟨a::k,hl⟩ rfl hz
          have he : y = z := e.injective (child_unique_parent T h₁ hZ)
          have hR := child_rank S h
          rw [he] at hR
          omega
  exact aux _ x y rfl h

theorem child_image_height_le (e : graph S ≃g graph T) {x : V S} (h : x ≠ root S) :
    height x ≤ height (e x) := by
  by_contra! hlt
  have hN : e x ≠ root T := fun he => h (e.injective (he.trans (iso_root e).symm))
  obtain ⟨y,hxy,hy⟩ := height_has_child hlt
  have hY : y ≠ root S := by
    intro he
    have hr := child_rank S hxy
    rw [he] at hr
    change 0 = _ at hr
    omega
  have hlt' := height_lt hN (iso_child e hxy)
  have hLe := child_image_height_le e hY
  exact (hLe.trans_lt hlt').ne hy
termination_by height x
decreasing_by exact height_lt h hxy

theorem child_image_height_eq (e : graph S ≃g graph T) {x : V S} (h : x ≠ root S) :
    height (e x) = height x := by
  have hN : e x ≠ root T := fun he => h (e.injective (he.trans (iso_root e).symm))
  have h₁ := child_image_height_le e h
  have h₂ := child_image_height_le e.symm hN
  have h₃ : e.symm (e x) = x := e.symm_apply_apply x
  exact (h₂.trans_eq (congrArg height h₃)).antisymm h₁

theorem iso_inclusion (e : graph S ≃g graph T) : S ⊆ T := by
  intro a ha
  let x : V S := ⟨[.inr a.val],⟨a.property,ha⟩⟩
  have hx : x ≠ root S := fun he => List.cons_ne_nil _ _ (congrArg Subtype.val he)
  have hchild := iso_child e (show child S (root S) x from ⟨_,rfl⟩)
  rw [iso_root e] at hchild
  obtain ⟨l,hl⟩ := hchild
  have hH := child_image_height_eq e hx
  have he : (e x).val = [l] := hl
  have hv : valid T [l] := he ▸ (e x).property
  have hQ : height (⟨[l],hv⟩ : V T) = code a.val :=
    (congrArg height (Subtype.ext he)).symm.trans hH
  cases l with
  | inl n =>
    change 0 = code a.val at hQ
    exact (a.property.ne hQ).elim
  | inr b =>
    change code b = code a.val at hQ
    have he' : b = a.val := code_injective hQ
    subst b
    obtain ⟨h₀,hh⟩ := hv
    exact hh

theorem iso_distinct (e : graph S ≃g graph T) : S = T :=
  Set.Subset.antisymm (iso_inclusion e) (iso_inclusion e.symm)

def treeFamily (μ : Cardinal.{u}) (hμ : ℵ₀ ≤ μ) : TreeFamily (Set (Pos μ)) μ where
  V := V
  tree := graph
  r := root
  conn := connected
  forest := acyclic
  cap := fun s => cardinal_bound s hμ
  distinct := fun ⟨e⟩ => iso_distinct e

noncomputable def posEmbedding (hμ : ℵ₀ ≤ μ) : O μ ↪ Pos μ where
  toFun a :=
    let hL := (Cardinal.isSuccLimit_ord hμ).succ_lt (code_lt a)
    ⟨below (Order.succ (code a)) hL,by simp only [code_below]; exact (zero_le).trans_lt (Order.lt_succ _)⟩
  inj' := by
    intro x y h
    apply code_injective
    have he := congrArg (fun p : Pos μ => code p.val) h
    simp only [code_below] at he
    exact Order.succ_injective he

theorem pos_card (hμ : ℵ₀ ≤ μ) : Cardinal.mk (Pos μ) = μ := by
  refine ((Cardinal.mk_subtype_le _).trans_eq (Cardinal.mk_ord_toType μ)).antisymm ?_
  exact (Cardinal.mk_ord_toType μ).symm.trans_le (Cardinal.mk_le_of_injective (posEmbedding hμ).injective)

theorem fans_count (hμ : ℵ₀ ≤ μ) : Cardinal.mk (Set (Pos μ)) = 2 ^ μ := by
  rw [Cardinal.mk_set,pos_card hμ]

#print axioms iso_distinct
#print axioms fans_count
end
end IU.Root.BlockIncidence.WholeStar.OrdinalFans
