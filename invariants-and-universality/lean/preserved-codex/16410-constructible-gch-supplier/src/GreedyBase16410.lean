import OrderBaseInner16410
/-! Partial wellorders of the constructible objects, and the next point chosen
by the first available ordinal label and lexicographic input pair. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
namespace IU16410.Construct.GreedyOrder
open ZFCModel Test
variable {M : ZFCModel.{0}} {U I T A B r s D x y z : Obj M}

def IWO (M : ZFCModel.{0}) (A r : Obj M) :=
  (∀ x, mem M x A → ¬hit M r x x) ∧
  (∀ x y z, mem M x A → mem M y A → mem M z A →
    hit M r x y → hit M r y z → hit M r x z) ∧
  (∀ x y, mem M x A → mem M y A → x=y ∨ hit M r x y ∨ hit M r y x) ∧
  (∀ S, (∀ x, mem M x S → mem M x A) → (∃ x, mem M x S) →
    ∃ x, mem M x S ∧ ∀ y, mem M y S → ¬hit M r y x)

theorem IWO.out (h : IWO M A r) : IWOrder M A.val r.val := by
  refine ⟨fun x hx => h.1 ⟨x,inL_down A.2 hx⟩ hx,?_,?_,?_⟩
  · intro x y z hx hy hz
    exact h.2.1 ⟨_,inL_down A.2 hx⟩ ⟨_,inL_down A.2 hy⟩ ⟨_,inL_down A.2 hz⟩ hx hy hz
  · intro x y hx hy
    exact Or.imp (congrArg Subtype.val) id
      (h.2.2.1 ⟨_,inL_down A.2 hx⟩ ⟨_,inL_down A.2 hy⟩ hx hy)
  rintro S e le ⟨x,hx⟩
  obtain ⟨a,m,b⟩ := h.2.2.2 ⟨S,e⟩ (fun _ q => le _ q) ⟨⟨x,inL_down e hx⟩,hx⟩
  exact ⟨a.val,m,fun y hy => b ⟨_,inL_down e hy⟩ hy⟩

theorem IWO.restrict (h : IWO M A r) (u : ∀ x, mem M x B → mem M x A) :
    IWO M B r :=
  ⟨fun _ m => h.1 _ (u _ m),fun _ _ _ i j k => h.2.1 _ _ _ (u _ i) (u _ j) (u _ k),
    fun _ _ i j => h.2.2.1 _ _ (u _ i) (u _ j),
    fun S b => h.2.2.2 S (fun _ m => u _ (b _ m))⟩

def Derive (M : ZFCModel.{0}) (T i x y z : Obj M) :=
  hit M T (ordPair M i (ordPair M x y)) z

def First (M : ZFCModel.{0}) (U I A z : Obj M) :=
  mem M z I ∧ ∀ i, mem M i I → mem M i U → ¬mem M i A → ¬mem M i z

def Allowed (M : ZFCModel.{0}) (U I T A i x y z : Obj M) :=
  mem M i I ∧ mem M x A ∧ mem M y A ∧ mem M z U ∧ ¬mem M z A ∧ Derive M T i x y z

def Earlier (M : ZFCModel.{0}) (r i x y j u v : Obj M) :=
  mem M i j ∨ i=j ∧ (hit M r x u ∨ x=u ∧ hit M r y v)

def Greedy (M : ZFCModel.{0}) (U I T A r z : Obj M) :=
  mem M z U ∧ ¬mem M z A ∧ (First M U I A z ∨
    ((¬∃ i, mem M i I ∧ mem M i U ∧ ¬mem M i A) ∧
      ∃ i x y, Allowed M U I T A i x y z ∧
        ∀ j u v w, Allowed M U I T A j u v w → ¬ Earlier M r j u v i x y))

theorem test_derive (M : ZFCModel.{0}) (t i x y z : Nat) :
    Test M (fun s => Derive M (s t) (s i) (s x) (s y) (s z)) := by
  have d : Test M (fun s => ∃ a b, a=ordPair M (s x) (s y) ∧
      b=ordPair M (s i) a ∧ hit M (s t) b (s z)) := by inner16410
  exact d.congr fun _ => ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

theorem test_allowed (M : ZFCModel.{0}) (u k t a i x y z : Nat) :
    Test M (fun s => Allowed M (s u) (s k) (s t) (s a) (s i) (s x) (s y) (s z)) := by
  unfold Allowed
  inner16410
  apply test_derive

theorem test_greedy (M : ZFCModel.{0}) (u i t a r z : Nat) :
    Test M (fun s => Greedy M (s u) (s i) (s t) (s a) (s r) (s z)) := by
  unfold Greedy First Earlier
  repeat first | apply test_allowed | apply Test.atom | apply Test.eq | apply Test.atp | apply Test.both | apply Test.either | apply Test.neg | apply Test.imp | apply Test.some | apply Test.every

end IU16410.Construct.GreedyOrder
