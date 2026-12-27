import IU823NoI
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

/- Internal words are numbers. A word w has length lo w and at i its
letter is bool (look w i). Redundant names for a cylinder are harmless.
The finite counts use only canonical binary words. -/
def Agree (a b : Real M) (n : N M) := ∀ i, i < n → bit a i = bit b i
def InCyl (a : Real M) (w : N M) :=
  ∀ i, i < lo w → bit a i = bool (look w i)
def Cyl (a : Real M) (n : N M) := tab n (bit a)
def Mark (B : Real M) (j w : N M) := M.mem (cp j w).v B.v
def OpenAt (B : Real M) (j : N M) (a : Real M) :=
  ∃ w, Mark B j w ∧ InCyl a w
def AllOpen (B a : Real M) := ∀ j, OpenAt B j a
def Dense (B : Real M) :=
  ∀ j w, ∃ a : Real M, InCyl a w ∧ OpenAt B j a

def Level (n w : N M) := ∃ a : Real M, w = Cyl a n
def Hit (B : Real M) (j n w : N M) :=
  ∃ a : Real M, w = Cyl a n ∧ ∃ t, lo t ≤ n ∧ Mark B j t ∧ InCyl a t
def Slot (B : Real M) (j n u : N M) :=
  ∃ w v, u = cp w v ∧ Hit B j n w ∧ Level j v
/-- Exactly the finite cardinal inequality |hit level n| · 2^j ≤ 2^n.
The witness is an internal injection into level n, using the model's
own finite words even when n exceeds every standard numeral. -/
def Small (B : Real M) :=
  ∀ j n, ∃ e : M.obj,
    (∀ u, Slot B j n u → Level n (val M e u)) ∧
    ∀ u v, Slot B j n u → Slot B j n v → val M e u = val M e v → u = v

def Rel (R : M.obj) (a b : Real M) := M.mem (M.ordered a.v b.v) R
def Typed (M : Model.{u}) (R : M.obj) :=
  ∀ z, M.mem z R → ∃ a b : Real M, z = M.ordered a.v b.v
def Total (M : Model.{u}) (R : M.obj) := ∀ a : Real M, ∃ b : Real M, Rel R a b

/-- Each true bit is a countable union of countable intersections of
opens. One real codes every row of every bit. -/
def Reads (C a b : Real M) :=
  ∀ i, bit b i = 1 ↔ ∃ j, ∀ k, OpenAt C (cp i (cp j k)) a
def Borel (G : M.obj) (C : Real M) :=
  (∀ z, M.mem z G ↔ ∃ a b : Real M, z = M.ordered a.v b.v ∧ Reads C a b) ∧
  (∀ a : Real M, ∃ b : Real M, Rel G a b) ∧
  ∀ a b d : Real M, Rel G a b → Rel G a d → b.v = d.v

def MeasurePart (M : Model.{u}) (R : M.obj) :=
  ∃ G : M.obj, ∃ C E : Real M, Borel G C ∧ Small E ∧
    ∀ a b : Real M, ¬ AllOpen E a → Rel G a b → Rel R a b
def CategoryPart (M : Model.{u}) (R : M.obj) :=
  ∃ G : M.obj, ∃ C D : Real M, Borel G C ∧ Dense D ∧
    ∀ a b : Real M, AllOpen D a → Rel G a b → Rel R a b

def Selection (M : Model.{u}) (R : M.obj) := MeasurePart M R ∧ CategoryPart M R
def Printed (M : Model.{u}) :=
  AD M → ∀ R : M.obj, Typed M R → Total M R → Selection M R

#check (∀ M : Model.{u}, AD M →
  ∀ R : M.obj, Typed M R → Total M R → MeasurePart M R ∧ CategoryPart M R)
#print IU821FO.Printed
#print IU821FO.Borel
#print IU821FO.Small

end IU821FO

