import ExtensionSets1636

/-! Cartesian products and internal graphs. Every edge is a literal
ordered pair in the object membership structure. -/
noncomputable section
namespace IU.Model1636.Extension
open EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def prodName (x y : Name A) : Name A :=
  .sup (x.idx × y.idx) (fun i => pair (x.item i.1) (y.item i.2))
    (fun i => x.weight i.1 ⊓ y.weight i.2)

theorem stable_pair_l (y z : Name A) : Stable (fun x => beq z (pair x y)) :=
  fun _ _ => transN inf_le_right (paired inf_le_left reflN)
theorem stable_pair_r (x z : Name A) : Stable (fun y => beq z (pair x y)) :=
  fun _ _ => transN inf_le_right (paired reflN inf_le_left)
theorem pair_witness (x y z : Name A) :
    (∃ a ∈ obj U x, ∃ b ∈ obj U y, obj U z = opair a b) ↔
      U.holds (mem z (prodName x y)) := by
  let F (a : Name A) := ⨆ j, y.weight j ⊓ beq z (pair a (y.item j))
  have hf : Stable F :=
    Stable.any (f := fun j a => y.weight j ⊓ beq z (pair a (y.item j)))
      (fun _ => (Stable.const _).and (stable_pair_l _ _))
  have he (a : Name A) : (∃ b ∈ obj U y, obj U z = opair (obj U a) b) ↔ U.holds (F a) :=
    exists_mem U y (stable_pair_r a z) (Q := fun b => obj U z = opair (obj U a) b)
      (fun b => by rw [opair_at,eq_obj])
  rw [exists_mem U x hf (Q := fun a => ∃ b ∈ obj U y, obj U z = opair a b) he]
  simp only [mem,prodName,idx,weight,item,iSup_prod,F,inf_iSup_eq,inf_assoc]

def product {U : Ultra A} (X Y : Obj U) :=
  obj U (prodName (onto U X).choose (onto U Y).choose)

theorem prod_iff (X Y z : Obj U) :
    z ∈ product X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, z = opair x y := by
  obtain ⟨w,rfl⟩ := onto U z
  rw [product,mem_obj,← pair_witness,(onto U X).choose_spec,(onto U Y).choose_spec]

theorem pair_iff (a b X Y : Obj U) :
    opair a b ∈ product X Y ↔ a ∈ X ∧ b ∈ Y := by
  rw [prod_iff]
  refine ⟨?_,fun ⟨ha,hb⟩ => ⟨a,ha,b,hb,rfl⟩⟩
  rintro ⟨x,hx,y,hy,e⟩
  obtain ⟨rfl,rfl⟩ := (opair_eq U).mp e
  exact ⟨hx,hy⟩

theorem prod_obj (x y : Name A) :
    product (obj U x) (obj U y) = obj U (prodName x y) := by
  refine ext U fun z => ?_
  obtain ⟨w,rfl⟩ := onto U z
  rw [prod_iff,pair_witness,mem_obj]

def Edge {U : Ultra A} (G x y : Obj U) := opair x y ∈ G
def Arr {U : Ultra A} (G X Y : Obj U) : Prop :=
  Sub G (product X Y) ∧ ∀ x ∈ X, ∃! y, y ∈ Y ∧ Edge G x y
def Surj {U : Ultra A} (G X Y : Obj U) : Prop :=
  Arr G X Y ∧ ∀ y ∈ Y, ∃ x ∈ X, Edge G x y
def Inj {U : Ultra A} (G X Y : Obj U) : Prop :=
  Arr G X Y ∧ ∀ x ∈ X, ∀ y ∈ X, ∀ z, Edge G x z → Edge G y z → x = y
def Equip {U : Ultra A} (X Y : Obj U) : Prop := ∃ G, Surj G X Y ∧ Inj G X Y

theorem edge_obj (g x y : Name A) :
    Edge (obj U g) (obj U x) (obj U y) ↔ U.holds (mem (pair x y) g) := by
  rw [Edge,opair_at,mem_obj]

variable {U}
theorem Arr.value {X Y G x : Obj U} (h : Arr G X Y) (hx : x ∈ X) :
    ∃ y ∈ Y, Edge G x y := (h.2 x hx).exists

theorem Arr.bounds {X Y G x y : Obj U} (h : Arr G X Y) (he : Edge G x y) :
    x ∈ X ∧ y ∈ Y := (pair_iff U ..).mp (h.1 _ he)

theorem Arr.unique {X Y G x y z : Obj U} (h : Arr G X Y)
    (he : Edge G x y) (hf : Edge G x z) : y = z :=
  (h.2 x (h.bounds he).1).unique ⟨(h.bounds he).2,he⟩ ⟨(h.bounds hf).2,hf⟩

theorem stable_edge (g x : Name A) : Stable (fun y => mem (pair x y) g) :=
  fun _ _ => member (paired reflN inf_le_left) inf_le_right

theorem stable_edge' (g y : Name A) : Stable (fun x => mem (pair x y) g) :=
  predicate_graph g y

theorem stable_edge₂ (g x y : Name A) : Stable (fun z => mem (pair (pair x y) z) g) :=
  stable_edge g _

end IU.Model1636.Extension
