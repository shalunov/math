import IU311Carriers
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

def InList (M : Model.{u}) (ar ops e j t w : M.obj) : Prop :=
  M.mem w (read M (read M ops j) (act M e (read M ar j) t))

def Occurs (M : Model.{u}) (I ar ops e w : M.obj) :=
  ∃ j, M.mem j I ∧ ∃ t, Vector M (read M ar j) t ∧ Injects M (read M ar j) t ∧
    InList M ar ops e j t w

def Support (M : Model.{u}) (I ar ops e w s : M.obj) :=
  ∀ r, M.mem r s ↔ ∀ j, M.mem j I → ∀ t, Vector M (read M ar j) t →
    Injects M (read M ar j) t → InList M ar ops e j t w → Seen M (read M ar j) t r

def Local (M : Model.{u}) (I ar ops e w s : M.obj) :=
  ∀ j, M.mem j I → ∀ t u, Vector M (read M ar j) t → Vector M (read M ar j) u →
    Injects M (read M ar j) t → Injects M (read M ar j) u →
    EqualShape M (read M ar j) t u →
    (∀ r, M.mem r s → ∀ i, M.mem i (read M ar j) →
      (M.mem r (read M t i) ↔ M.mem r (read M u i))) →
    (InList M ar ops e j t w ↔ InList M ar ops e j u w)

def EmbedsCantor (M : Model.{u}) (k : M.obj) :=
  On M (Cantor M) k ∧ Injects M (Cantor M) k ∧
  (∀ x, M.mem x (Cantor M) → M.mem (read M k x) (Cantor M)) ∧
  ∀ x, M.mem x (Cantor M) → ∀ n : N M, ∃ m : N M, ∀ y, M.mem y (Cantor M) →
    (∀ i : N M, i < m → (M.mem i.v x ↔ M.mem i.v y)) →
    ∀ i : N M, i < n → (M.mem i.v (read M k x) ↔ M.mem i.v (read M k y))

/-- The finite index graph may repeat a unary operation. A positive mask
places the cell inside the union. A one-entry family recovers a unary list. -/
def UnaryFamily (M : Model.{u}) (I ar n a : M.obj) :=
  M.mem n M.omega ∧ On M n a ∧
    ∀ i, M.mem i n → M.mem (read M a i) I ∧ read M ar (read M a i) = (1 : N M).v
def Cell (M : Model.{u}) (I ar n a mask : M.obj) :=
  UnaryFamily M I ar n a ∧ M.sub mask n ∧ mask ≠ M.empty
def Emits (M : Model.{u}) (ops e n a mask S w : M.obj) :=
  ∀ i, M.mem i n → (M.mem i mask ↔ M.mem w
    (read M (read M ops (read M a i)) (unary M (read M e S))))
def Block (M : Model.{u}) (I ar ops e n a mask F w : M.obj) :=
  Support M I ar ops e w F ∧ ∃ S, Xh M S ∧ Emits M ops e n a mask S w
def Varies (M : Model.{u}) (ops e n a mask : M.obj) :=
  ∃ S T w, Xh M S ∧ Xh M T ∧ Emits M ops e n a mask S w ∧ ¬ Emits M ops e n a mask T w
def Sections (M : Model.{u}) (I ar ops e : M.obj) :=
  ∀ n a b, Cell M I ar n a b →
    (∀ S, Xh M S → ∀ w, Emits M ops e n a b S w ↔
      ∃ F, Small M F ∧ M.sub F S ∧ Block M I ar ops e n a b F w) ∧
    (∀ F G w, Block M I ar ops e n a b F w → Block M I ar ops e n a b G w → F = G) ∧
    (Varies M ops e n a b → ∀ F, Small M F → M.sub F (Cantor M) →
      ∃ B, X M B ∧ ∀ w, M.mem w B ↔ Block M I ar ops e n a b F w) ∧
    (∀ c, Cell M I ar n a c → b ≠ c → ∀ S T w, Xh M S → Xh M T →
      Emits M ops e n a b S w → ¬ Emits M ops e n a c T w) ∧
    ∀ m d c, Cell M I ar m d c → ∀ S T U, Xh M S → Xh M T →
      (∀ r, M.mem r U ↔ M.mem r S ∧ M.mem r T) → ∀ w,
      (Emits M ops e n a b S w ∧ Emits M ops e m d c T w ↔
        Emits M ops e n a b U w ∧ Emits M ops e m d c U w)

def ListAnswers (M : Model.{u}) (I ar ops e : M.obj) :=
  (∃ k, EmbedsCantor M k ∧ ∀ x, M.mem x (Cantor M) →
    ¬ Occurs M I ar ops e (read M k x)) ∧
  (∀ w, Occurs M I ar ops e w → ∃ s, Small M s ∧ Support M I ar ops e w s ∧
    Local M I ar ops e w s) ∧ Sections M I ar ops e

def Printed311AD (M : Model.{u}) :=
  ∀ I ar ops J len ord, Family M I ar ops (Xh M) → Family M J len ord M.Ordinal →
    ∃ e l, Copy M e l ∧ OrdinalAnswers M J len ord e ∧ ListAnswers M I ar ops e

theorem ordinal_of_printed (h : Printed311AD M) : Ordinal311 M := by
  intro I ar ord ho
  obtain ⟨e,l,hc,ha,_⟩ := h _ _ _ _ _ _ (family_empty M (Xh M)) ho
  exact ⟨e,l,hc,ha⟩

theorem ordinal_projection
    (h : ∀ M : Model.{u}, AD M → Printed311AD M) :
    ∀ M : Model.{u}, AD M → Ordinal311 M :=
  fun M hM => ordinal_of_printed (h M hM)

end IU311Internal
