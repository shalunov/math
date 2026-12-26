import TensorEmbedding1636

/-! The output is the entire Cantor group on the same Boolean algebra,
transported along the actual final enumeration of real names. -/
noncomputable section
namespace IU.Model1636.Hosts.Binary
open Steps IU1631 IU1632 IU1633 RealCount IU1645
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
abbrev Y (A : Type) := ℕ → AsBoolRing A
def asY (z : RealName A) : Y A := fun n => toBoolRing (z n)
def bits (y : Y A) : RealName A := fun n => ofBoolRing (y n)
theorem twice (y : Y A) : y+y=0 := funext fun n => BooleanRing.add_self (y n)
instance yModule : Module K (Y A) := AddCommGroup.zmodModule (n := 2) (by
  intro x; rw [two_smul]; exact twice x)
def mask (p : A) (y : Y A) : Y A := fun n => toBoolRing p * y n
theorem mask_add (p : A) (x y : Y A) : mask p (x+y) = mask p x + mask p y :=
  funext fun n => mul_add _ (x n) (y n)
theorem mask_zero (p : A) : mask p 0 = 0 := funext fun _ => mul_zero _
theorem masked (p : A) (x y : Y A) :
    mask p x = mask p y ↔ Agree p (bits x) (bits y) :=
  ⟨fun h n => congrFun h n,fun h => funext h⟩

variable {r : V → RealName A} (hr : Bijection r)
def readY (r : V → RealName A) (x : Point A) := asY (realOfColor r x)
def writeY (z : Y A) : Point A := reindex r hr (bits z)

@[simp] theorem read_write (z : Y A) : readY r (writeY hr z) = z := by
  suffices h : realOfColor r (reindex r hr (bits z)) = bits z from congrArg asY h
  funext n
  refine by_cases_index (reindex r hr (bits z)) fun i => ?_
  exact (realOfColor_at r _ i le_rfl n).trans
    ((below.mp (show (reindex r hr (bits z)).piece i ≤ coincide (bits z) (r i) from le_rfl)) n).symm

include hr in
theorem matchY (q : A) (x y : Point A) :
    q ≤ x.agree y ↔ mask q (readY r x) = mask q (readY r y) :=
  (show q ≤ x.agree y ↔ Agree q (bits (readY r x)) (bits (readY r y)) from
    ⟨paste_congr r,paste_reflect hr⟩).trans (masked _ _ _).symm

def out : GroupName A lam where
  carrier _ := ⊤
  unit := writeY hr 0
  inv := id
  mul x y := writeY hr (readY r x + readY r y)

@[simp] theorem out_zero : readY r (out hr).unit = 0 := read_write hr _
@[simp] theorem out_mul (x y : Point A) :
    readY r ((out hr).mul x y) = readY r x + readY r y := read_write hr _

theorem output : Elementary (out hr) ⊤ := by
  have two (q : A) (x : Point A) : q ≤ ((out hr).mul x x).agree (out hr).unit := by
    rw [matchY hr,out_mul,twice,out_zero]
  refine ⟨⟨⟨fun _ _ _ _ _ _ => le_top,le_top,fun _ _ _ _ => le_top,
    fun _ _ _ _ _ _ => le_top,fun _ _ _ _ _ he => he,?_,?_,?_,?_,fun b _ x _ => two b x⟩,
    ?_⟩,fun b _ x _ => two b x⟩
  · intro b _ x y z t _ _ hx hy
    rw [matchY hr] at hx hy ⊢
    rw [out_mul,out_mul,mask_add,mask_add,hx,hy]
  · intro b _ x y z _ _ _
    rw [matchY hr,out_mul,out_mul,out_mul,out_mul,add_assoc]
  · intro b _ x _
    rw [matchY hr,out_mul,out_zero,zero_add]
  · intro b _ x _
    rw [matchY hr,out_mul,out_zero,add_zero]
  · intro b _ x y _ _
    rw [matchY hr,out_mul,out_mul,add_comm]

def liftY : Y A →ₗ[K] Section (output hr) := AddMonoidHom.toZModLinearMap 2 {
  toFun := fun y => ⟨writeY hr y,le_top,by rw [compl_top]; exact bot_le⟩
  map_zero' := rfl
  map_add' := by
    intro a b
    apply Section.ext
    refine Test.trans ?_ (rev (Section.add_at _ _))
    change (⊤ : A) ≤ (writeY hr (a+b)).agree ((out hr).mul (writeY hr a) (writeY hr b))
    rw [matchY hr,out_mul,read_write,read_write,read_write] }

@[simp] theorem liftY_val (y : Y A) : (liftY hr y).val = writeY hr y := rfl

end IU.Model1636.Hosts.Binary
