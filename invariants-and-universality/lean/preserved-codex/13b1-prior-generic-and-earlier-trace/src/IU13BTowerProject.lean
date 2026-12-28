import IU13BTowerIntersect

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}


theorem Change.extends (e : M.Map g B κ) (m : M.Map f A κ) (h : M.sub g f)
    (l : M.Map a κ X) (i : M.Map y B κ) (j : M.Map z A κ)
    (p : Change M a g y) (q : Change M a f z) : M.sub y z := by
  intro t ht
  obtain ⟨k,h₀,rfl⟩ := i.1 _ ht
  have v := h _ (e.2 k h₀).2
  have y₀ := (pair_domain m v).1
  rw [p.equal e l i h₀,←map_at m v,←q.equal m l j y₀]
  exact (j.2 _ y₀).2

/-- Exact projection of the filter, with no chosen tuple outside the model. -/
theorem coherent (u : Ultra M κ μ) 
    (e : M.Map g B κ) (m : M.Map f A κ) (h : M.sub g f)
    (rel : ∀ y z, M.Map y B κ → M.Map z A κ → M.sub y z → (M.mem y S ↔ M.mem z R)) :
    Big M κ μ B g S ↔ Big M κ μ A f R := by
  constructor
  · rintro ⟨X,x₀,p⟩
    refine ⟨X,x₀,?_⟩
    intro a z i j l
    obtain ⟨y,k,c⟩ := compose e (widen i.1 (u.sets _ x₀))
    exact (rel _ _ k j (Change.extends e m h i.1 k j c l)).mp (p _ _ i k c)
  rintro ⟨X,x₀,p⟩
  refine ⟨X,x₀,?_⟩
  intro a y i j l
  obtain ⟨z,k,c⟩ := compose m (widen i.1 (u.sets _ x₀))
  exact (rel _ _ j k (Change.extends e m h i.1 j k l c)).mpr (p _ _ i k c)

def At (M : ZFCModel.{0}) (κ μ A f R : M.obj) :=
  ∃ h, M.Map h A κ ∧ M.sub h f ∧ Big M κ μ A h R

theorem restrict_change (v : M.Map g F κ)
    (z : Change M a f g) (s : M.sub A F) (j : M.Map h A κ) (i : M.sub h f) :
    ∃ u, M.Map u A κ ∧ M.sub u g ∧ Change M a h u := by
  obtain ⟨u,m,p⟩ := Wadge.restrict_map v s
  refine ⟨u,m,p,?_⟩
  intro k w c
  obtain ⟨y,b,t⟩ := z _ _ (i _ c)
  have h₀ := (pair_domain j c).1
  have t₀ := (map_at v (p _ (m.2 k h₀).2)).symm.trans (map_at v t)
  exact ⟨_,b,t₀ ▸ (m.2 k h₀).2⟩

end IU13B1.Towers
