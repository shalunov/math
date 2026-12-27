import TernaryStreams1636

/-! A named output subgroup on the ordinal. Only the canonical real
codes belong to the carrier, locally on each Boolean condition. -/
noncomputable section
namespace IU.Model1636.Hosts.Ternary
open Steps IU1631 IU1632 IU1633 RealCount IU1645
variable {A : Type} [CompleteBooleanAlgebra A] {p q : A}
  {r : V → RealName A} (hr : Bijection r)

def out : GroupName A lam where
  carrier x := x.agree (writeY hr (readY r x))
  unit := writeY hr 0
  inv x := writeY hr (readY r x + readY r x)
  mul x y := writeY hr (readY r x + readY r y)

theorem typed_write (q : A) (z : Y A) : (out hr).has q (writeY hr z) := by
  change q ≤ (writeY hr z).agree (writeY hr (readY r (writeY hr z)))
  rw [read_write]; exact refl _ _

theorem matchY {x y : Point A} (hx : (out hr).has q x) (hy : (out hr).has q y) :
    q ≤ x.agree y ↔ mask q (readY r x) = mask q (readY r y) :=
  ⟨read_eq r,fun h => Test.trans hx (Test.trans ((write_eq hr q _ _).mpr h) (rev hy))⟩

@[simp] theorem out_zero : readY r (out hr).unit = 0 := read_write hr _
@[simp] theorem out_mul (x y : Point A) :
    readY r ((out hr).mul x y) = readY r x + readY r y := read_write hr _
theorem tripleY (z : Y A) : z+z+z = 0 := funext fun n => third (z n)
theorem out_congr {a b c d : Point A} (ha : q ≤ a.agree c) (hb : q ≤ b.agree d) :
    q ≤ ((out hr).mul a b).agree ((out hr).mul c d) := by
  apply (write_eq hr _ _ _).mpr
  rw [mask_add,mask_add,read_eq r ha,read_eq r hb]

theorem output : Elementary (out hr) ⊤ := by
  have three (q : A) (x : Point A) : q ≤ ((out hr).mul ((out hr).mul x x) x).agree (out hr).unit := by
    apply (write_eq hr _ _ _).mpr
    rw [out_mul,tripleY]
  refine ⟨⟨⟨?_,typed_write hr _ _,fun _ _ _ _ => typed_write hr _ _,
    fun _ _ _ _ _ _ => typed_write hr _ _,fun _ _ _ _ _ h => out_congr hr h h,
    fun _ _ _ _ _ _ _ _ => out_congr hr,?_,?_,?_,fun b _ x _ => three b x⟩,
    ?_⟩,fun b _ x _ => three b x⟩
  · intro b _ x y hx e
    exact Test.trans (rev e) (Test.trans hx ((write_eq hr _ _ _).mpr (read_eq r e)))
  · intro b _ x y z _ _ _
    apply (write_eq hr _ _ _).mpr
    rw [out_mul,out_mul,add_assoc]
  · intro b _ x hx
    refine Test.trans ?_ (rev hx)
    apply (write_eq hr _ _ _).mpr
    rw [out_zero,zero_add]
  · intro b _ x hx
    refine Test.trans ?_ (rev hx)
    apply (write_eq hr _ _ _).mpr
    rw [out_zero,add_zero]
  · intro b _ x y _ _
    apply (write_eq hr _ _ _).mpr
    rw [add_comm]

def liftY : Y A →ₗ[K] Section (output hr) := AddMonoidHom.toZModLinearMap 3 {
  toFun := fun y => ⟨writeY hr y,typed_write hr _ _,by rw [compl_top]; exact bot_le⟩
  map_zero' := rfl
  map_add' := by
    intro a b
    apply Section.ext
    refine Test.trans ?_ (rev (Section.add_at _ _))
    change (⊤ : A) ≤ (writeY hr (a+b)).agree ((out hr).mul (writeY hr a) (writeY hr b))
    apply (write_eq hr _ _ _).mpr
    rw [read_write,read_write] }

@[simp] theorem liftY_val (y : Y A) : (liftY hr y).val = writeY hr y := rfl
end IU.Model1636.Hosts.Ternary
