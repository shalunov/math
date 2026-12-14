module

public import Frames

/-! Geometric index coding: the incidence graph and equivariant fits. -/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Index
open Module Spectral
variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

namespace Frame

def highest (F V : Type*) [Field F] [AddCommGroup V] [Module F V] : Frame F V where
  X := ⊤
  Y := ⊥
  split := isCompl_top_bot

def extend (W : Type*) [AddCommGroup W] [Module F W] (P : Frame F V) : Frame F (V × W) where
  X := P.X.prod ⊥
  Y := P.Y.prod ⊤
  split := by
    constructor
    · rw [disjoint_iff,Submodule.prod_inf_prod,P.split.inf_eq_bot,inf_top_eq,Submodule.prod_bot]
    · rw [codisjoint_iff,Submodule.prod_sup_prod,P.split.sup_eq_top,bot_sup_eq,Submodule.prod_top]

def standard (F V W : Type*) [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] : Frame F (V × W) :=
  extend W (highest F V)

lemma mem_X {y : V × W} : y ∈ (standard F V W).X ↔ y.2 = 0 := by
  simp [standard,extend,highest]

lemma mem_Y {y : V × W} : y ∈ (standard F V W).Y ↔ y.1 = 0 := by
  simp [standard,extend,highest]

lemma below_standard (P : Frame F V) :
    (extend W P).below (standard F V W) := by
  constructor
  · intro x hx
    exact mem_X.mpr ((Submodule.mem_bot F).mp hx.2)
  · intro x hx
    exact ⟨by rw [mem_Y.mp hx];exact P.Y.zero_mem, Submodule.mem_top⟩

variable [FiniteDimensional F V] [FiniteDimensional F W]

lemma size_extend (P : Frame F V) : (extend W P).size = P.size := by
  unfold size extend
  rw [(Submodule.prodEquiv P.X (⊥ : Submodule F W)).finrank_eq,Module.finrank_prod]
  simp

lemma size_standard : (standard F V W).size = finrank F V := by
  rw [standard,size_extend]
  exact finrank_top F V

lemma pack {k : ℕ} (h : k ≤ finrank F V) : ∃ P : Frame F V, P.size = k := by
  let X := Fin k → F
  let Y := Fin (finrank F V - k) → F
  have he : finrank F (X × Y) = finrank F V := by
    simp only [X,Y,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  let g := LinearEquiv.ofFinrankEq _ _ he
  exact ⟨(standard F X Y).move g,by rw [size_move,size_standard];simp [X]⟩

variable {Z : Type*} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]
lemma coordinates (P : Frame F Z) (hx : finrank F V = P.size)
    (ht : finrank F V + finrank F W = finrank F Z) :
    ∃ g : (V × W) ≃ₗ[F] Z, (standard F V W).move g = P := by
  have hy : finrank F W = finrank F P.Y := by
    have hh := Submodule.finrank_add_eq_of_isCompl P.split
    unfold size at hx
    omega
  let f : V ≃ₗ[F] P.X := LinearEquiv.ofFinrankEq _ _ hx
  let e : W ≃ₗ[F] P.Y := LinearEquiv.ofFinrankEq _ _ hy
  let g := (LinearEquiv.prodCongr f e).trans (Submodule.prodEquivOfIsCompl _ _ P.split)
  have hl (x : V) : g (x,0) = (f x).val := by simp [g]
  have hr (y : W) : g (0,y) = (e y).val := by simp [g]
  refine ⟨g,?_⟩
  ext1
  · apply le_antisymm
    · rintro _ ⟨⟨x,y⟩,h,rfl⟩
      have h0 : y = 0 := mem_X.mp h
      subst y
      change g (x,0) ∈ P.X
      rw [hl]
      exact (f x).property
    · intro z hz
      obtain ⟨x,hx⟩ := f.surjective ⟨z,hz⟩
      exact ⟨(x,0),mem_X.mpr rfl,(hl x).trans (congrArg Subtype.val hx)⟩
  · apply le_antisymm
    · rintro _ ⟨⟨x,y⟩,h,rfl⟩
      have h0 : x = 0 := mem_Y.mp h
      subst x
      change g (0,y) ∈ P.Y
      rw [hr]
      exact (e y).property
    · intro z hz
      obtain ⟨y,hy⟩ := e.surjective ⟨z,hz⟩
      exact ⟨(0,y),mem_Y.mpr rfl,(hr y).trans (congrArg Subtype.val hy)⟩

lemma contains {d : ℕ} (P : Frame F V) (h : d ≤ P.size) :
    ∃ i : Node F V d, i.val.below P := by
  have hc : finrank F P.X + finrank F P.Y = finrank F V :=
    Submodule.finrank_add_eq_of_isCompl P.split
  obtain ⟨g,hg⟩ := coordinates P (V:=P.X) (W:=P.Y) rfl hc
  obtain ⟨A,hA⟩ := pack (F:=F) (V:=P.X) h
  refine ⟨⟨(extend P.Y A).move g,by rw [size_move,size_extend,hA]⟩,?_⟩
  have he := move_below g (below_standard (W:=P.Y) A)
  rwa [hg] at he

end Frame
end Index
