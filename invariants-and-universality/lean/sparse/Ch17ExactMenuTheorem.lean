module
public import BridgePacketBodyOrderExact
public import Ch17ExactMenuGraphTheorem

@[expose] public section
open scoped Cardinal Classical
open SimpleGraph
universe u
namespace IU.Root.BlockIncidence.ForestMenus
open OpenMenu MenuNormalization MenuTail MenuTheorem
noncomputable section
open IU.ValencyUpper

/-- A presentation of the marked open rooted tree obtained by deleting the
initial bridge. Its comparison reads the actual rooted tree only, not the
deleted parent or the incidence-tag names of its presentation. -/
structure OpenTree (κ b : Cardinal.{u}) where
  presentation : BridgePacket κ b

abbrev OpenTree.graph {κ b : Cardinal.{u}} (p : OpenTree κ b) := bodyGraph p.presentation
abbrev OpenTree.root {κ b : Cardinal.{u}} (p : OpenTree κ b) := bodyRoot p.presentation

instance {κ b : Cardinal.{u}} : Preorder (OpenTree κ b) where
  le x y := Nonempty (BodyMap x.presentation y.presentation)
  le_refl x := body_order_iff.mpr (le_refl x.presentation)
  le_trans x y z h₁ h₂ := body_order_iff.mpr ((body_order_iff.mp h₁).trans (body_order_iff.mp h₂))

def openTreeIso (κ b : Cardinal.{u}) : OpenTree κ b ≃o BridgePacket κ b where
  toFun p := p.presentation
  invFun p := ⟨p⟩
  left_inv p := by cases p; rfl
  right_inv _ := rfl
  map_rel_iff' := body_order_iff.symm

def menuIso {X Y : Type u} [Preorder X] [Preorder Y] (e : X ≃o Y) (b : Cardinal.{u}) :
    Menu X b ≃o Menu Y b where
  toFun M := ⟨e '' M.items,Cardinal.mk_image_le.trans M.bound⟩
  invFun M := ⟨e.symm '' M.items,Cardinal.mk_image_le.trans M.bound⟩
  left_inv M := by cases M with | mk s h => simp [Set.image_image]
  right_inv M := by cases M with | mk s h => simp [Set.image_image]
  map_rel_iff' := by
    intro A B
    constructor
    · intro h x hx
      obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := h (e x) ⟨x,hx,rfl⟩
      exact ⟨y,hy,e.le_iff_le.mp he⟩
    · intro h z hz
      obtain ⟨x,hx,rfl⟩ := hz
      obtain ⟨y,hy,hxy⟩ := h x hx
      exact ⟨e y,⟨y,hy,rfl⟩,e.le_iff_le.mpr hxy⟩

abbrev TreeProduct (κ k : Cardinal.{u}) :=
  TailProduct (fun d : InfLevel κ => OpenTree κ d.val.value) infiniteValue k

def treeProductIso (κ k : Cardinal.{u}) : TreeProduct κ k ≃o InfProduct bridgePalette κ 2 k where
  toFun f d := menuIso (openTreeIso κ (infiniteValue d.val)) (infiniteValue d.val) (f d)
  invFun f d := (menuIso (openTreeIso κ (infiniteValue d.val)) (infiniteValue d.val)).symm (f d)
  left_inv f := funext (fun d => (menuIso (openTreeIso κ (infiniteValue d.val)) (infiniteValue d.val)).symm_apply_apply _)
  right_inv f := funext (fun d => (menuIso (openTreeIso κ (infiniteValue d.val)) (infiniteValue d.val)).apply_symm_apply _)
  map_rel_iff' := by
    intro x y
    constructor
    · intro h d
      exact (menuIso (openTreeIso κ (infiniteValue d.val)) (infiniteValue d.val)).le_iff_le.mp (h d)
    · intro h d
      exact (menuIso (openTreeIso κ (infiniteValue d.val)) (infiniteValue d.val)).le_iff_le.mpr (h d)

section Tail
variable {I : Type u} (Q : I → Type u) [∀ i, Preorder (Q i)] (b : I → Cardinal.{u})

theorem tail_cof_antitone {k l : Cardinal.{u}} (h : k ≤ l) :
    Order.cof (TailProduct Q b l) ≤ Order.cof (TailProduct Q b k) := by
  classical
  let restrict (X : TailProduct Q b k) : TailProduct Q b l := fun i => X ⟨i.val,h.trans i.property⟩
  let extend (X : TailProduct Q b l) : TailProduct Q b k := fun i =>
    if h' : l ≤ b i.val then X ⟨i.val,h'⟩ else empty (b i.val)
  apply (orderCof_le_iff_cofinalAt _).mpr
  have hC := (orderCof_le_iff_cofinalAt (Order.cof (TailProduct Q b k))).mp le_rfl
  apply cofinalAt_of_coding extend restrict ?_ _ hC
  intro X Y hXY i
  simpa only [extend,restrict,dite_eq_left i.property] using hXY ⟨i.val,h.trans i.property⟩

theorem tail_minimum_invariant {k l κ : Cardinal.{u}} (h : k ≤ l) (hl : l < κ) :
    tailMinimum Q b k κ = tailMinimum Q b l κ := by
  have hk := h.trans_lt hl
  obtain ⟨x,hx⟩ := tailMinimum_attained Q b k κ hk
  obtain ⟨y,hy⟩ := tailMinimum_attained Q b l κ hl
  apply le_antisymm
  · rw [← hy]
    exact ciInf_le' (fun j : Cutoff k κ => Order.cof (TailProduct Q b j.val))
      (⟨y.val,h.trans y.property.1,y.property.2⟩ : Cutoff k κ)
  · rw [← hx]
    let z : Cutoff l κ := ⟨max l x.val,le_max_left _ _,max_lt hl x.property.2⟩
    have hz := ciInf_le' (fun j : Cutoff l κ => Order.cof (TailProduct Q b j.val)) z
    exact hz.trans (tail_cof_antitone Q b (le_max_right l x.val))

end Tail

def forestMinimum (κ : Cardinal.{u}) : Cardinal.{u} :=
  tailMinimum (fun d : InfLevel κ => OpenTree κ d.val.value) infiniteValue 0 κ

def forestEventuallySmall (κ : Cardinal.{u}) : Prop :=
  EventuallySmall (fun d : InfLevel κ => OpenTree κ d.val.value) infiniteValue 0 κ

theorem forest_menu_minimum (α : Ordinal.{u}) (hLam : (ℵ_ α).IsSingular)
    (h : max 2 (scaleCount α) < ℵ_ α) :
    forestMinimum (ℵ_ α) = menuMinimum bridgePalette (ℵ_ α) 2 (scaleCount α) := by
  let k := Order.succ (max 2 (scaleCount α))
  have hk : k < ℵ_ α := hLam.isSuccLimit.succ_lt h
  rw [forestMinimum,tail_minimum_invariant _ _ (show (0 : Cardinal.{u}) ≤ k from zero_le) hk]
  unfold tailMinimum menuMinimum
  apply congrArg iInf
  funext j
  exact (treeProductIso (ℵ_ α) j.val).cof_congr

theorem uni_val_menus_forest (α : Ordinal.{u}) (hLam : (ℵ_ α).IsSingular)
    (h : max 2 (scaleCount α) < ℵ_ α) (q : Cardinal.{u}) :
    (ForestHost.ForestCover (ℵ_ α) q ↔ forestMinimum (ℵ_ α) ≤ q) ∧
    (ForestHost.ForestCover (ℵ_ α) 1 ↔ forestEventuallySmall (ℵ_ α)) := by
  have f (q : Cardinal.{u}) : ForestHost.ForestCover (ℵ_ α) q ↔ forestMinimum (ℵ_ α) ≤ q := by
    rw [forest_menu_cover,forest_menu_minimum α hLam h]
    exact (uni_val_menus_graph α (P:=bridgePalette) hLam le_rfl h q).1
  refine ⟨f q,(f 1).trans ?_⟩
  have hp : 0 < ℵ_ α := Cardinal.aleph_pos α
  have hl := tailMinimum_one_le (fun d : InfLevel (ℵ_ α) => OpenTree (ℵ_ α) d.val.value)
    infiniteValue 0 (ℵ_ α) hp
  exact (Iff.intro (fun h' => h'.antisymm hl) (fun h' => h'.le)).trans
    (tailMinimum_one_iff _ _ _ _ hp (fun d => d.property))

/-- The complete statement of Theorem 17.4.2 (uni:val:menus).
An inequality with an arbitrary budget represents the stated equality of
joint numbers, without making any arbitrary choice of a least host family. -/
theorem uni_val_menus (α : Ordinal.{u}) (m q : Cardinal.{u}) (P : Palette.{u})
    (hLam : (ℵ_ α).IsSingular) (hm : 2 ≤ m) (h : max m (scaleCount α) < ℵ_ α) :
    (MenuInternalCover P m (ℵ_ α) q ↔ menuMinimum P (ℵ_ α) m (scaleCount α) ≤ q) ∧
    (MenuArbitraryCover P m (ℵ_ α) q ↔ menuMinimum P (ℵ_ α) m (scaleCount α) ≤ q) ∧
    (MenuInternalCover P m (ℵ_ α) 1 ↔
      ∃ k : Cardinal.{u}, max m (scaleCount α) < k ∧ k < ℵ_ α ∧
        ∀ d : IU.Root.BlockIncidence.BridgePacket.Tail (ℵ_ α) k, Order.cof (Packet P (ℵ_ α) m d.val.value) ≤ d.val.value) ∧
    (ForestHost.ForestCover (ℵ_ α) q ↔ forestMinimum (ℵ_ α) ≤ q) ∧
    (ForestHost.ForestCover (ℵ_ α) 1 ↔ forestEventuallySmall (ℵ_ α)) := by
  have G := uni_val_menus_graph α (P:=P) hLam hm h q
  have F := uni_val_menus_forest α hLam ((max_le_max hm le_rfl).trans_lt h) q
  exact ⟨G.1,G.2,uni_val_menus_one α (P:=P) hLam hm h,F.1,F.2⟩

#print axioms uni_val_menus
#print axioms forest_menu_minimum
#print axioms uni_val_menus_forest
end
end IU.Root.BlockIncidence.ForestMenus
