import IUA41Shears

noncomputable section
open InvariantsUniversality.JPCube (Cantor fairHaar boolXor)
attribute [local instance] boolXor
namespace IUA41


namespace Shear
open Oct

def swapXY (u : Triple) : Triple := (u.2.1, u.1, u.2.2)
def swapYZ (u : Triple) : Triple := (u.1, u.2.2, u.2.1)
def first (f : Cantor → Cantor) (u : Triple) : Triple := (f u.1, u.2.1, u.2.2)
def re (e : Equiv.Perm ℕ) (v : Cantor) : Cantor := fun n => v (e n)
def dxy (e : Equiv.Perm ℕ) (u : Triple) : Triple :=
  (re e u.1, re e.symm u.2.1, u.2.2)
def dxz (e : Equiv.Perm ℕ) (u : Triple) : Triple :=
  (re e u.1, u.2.1, re e.symm u.2.2)

/-- Closure of the transformations which fix a given vector, or preserve a
given event. It suffices to check the three individual root groups. -/
structure Words {ι : Type} [Fintype ι] (p : ι → Operator) (t : Cantor)
    (H : (Triple → Triple) → Prop) : Prop where
  chain : ∀ {f g}, H f → H g → H (g ∘ f)
  unit : ∃ i, (p i).run = id
  ha : ∀ i, H ((A p t).move i)
  hb : ∀ i, H (B.move i)
  hc : ∀ i, H (C.move i)

namespace Words
variable {ι : Type} [Fintype ι] {p : ι → Operator} {t : Cantor}
  {H : (Triple → Triple) → Prop} (h : Words p t H)
include h

theorem input {f : Cantor → Cantor} (hf : ∃ i, (p i).run = f) : H (xy f) := by
  obtain ⟨i,rfl⟩ := hf
  obtain ⟨a,ha⟩ := Coeff.single p i
  have e : (A p t).move (a,0) = xy (p i).run := by
    funext u; simp only [A, xy, lin, ha, scale_zero, add_zero]
  exact e ▸ h.ha (a,0)

theorem translate : H (xy (fun _ => t)) := by
  have e : (A p t).move (0,one) = xy (fun _ => t) := by
    funext u; simp [A, xy, lin, Coeff.zero, scale_one]
  exact e ▸ h.ha (0,one)

theorem identityXY : H (xy id) := h.input h.unit

theorem identityYZ : H (yz id) := by
  have e : B.move one = yz id := by funext u; simp [B, yz, scale_one]
  exact e ▸ h.hb one

theorem identityZX : H (zx id) := by
  have e : C.move one = zx id := by funext u; simp [C, zx, scale_one]
  exact e ▸ h.hc one

theorem identityYX : H (yx id) := by
  have e : yz id ∘ zx id ∘ yz id ∘ zx id = yx id := by
    funext u
    simp only [Function.comp_apply, yz, zx, yx, id_eq, cancel_right]
    rw [add_comm u.2.2 u.1, ← add_assoc, cancel_right]
  rw [← e]
  exact h.chain (h.chain (h.chain h.identityZX h.identityYZ) h.identityZX) h.identityYZ

theorem identityZY : H (zy id) := by
  have e : zx id ∘ xy id ∘ zx id ∘ xy id = zy id := by
    funext u
    simp only [Function.comp_apply, zx, xy, zy, id_eq, cancel_right]
    rw [add_comm u.1 u.2.1, ← add_assoc, cancel_right]
  rw [← e]
  exact h.chain (h.chain (h.chain h.identityXY h.identityZX) h.identityXY) h.identityZX

omit h in
private theorem swapStep (x y : Cantor) : y + (x + y) = x := by
  rw [add_comm x, cancel_left]

theorem swap12 : H swapXY := by
  have e : xy id ∘ yx id ∘ xy id = swapXY := by
    funext u
    simp only [Function.comp_apply, xy, yx, swapXY, id_eq, swapStep]
    rw [add_comm u.1, cancel_right]
  rw [← e]
  exact h.chain (h.chain h.identityXY h.identityYX) h.identityXY

theorem swap23 : H swapYZ := by
  have e : yz id ∘ zy id ∘ yz id = swapYZ := by
    funext u
    simp only [Function.comp_apply, yz, zy, swapYZ, id_eq, swapStep]
    rw [add_comm u.2.1, cancel_right]
  rw [← e]
  exact h.chain (h.chain h.identityYZ h.identityZY) h.identityYZ

theorem xz_of {f : Cantor → Cantor} (hf : H (xy f)) : H (xz f) :=
  h.chain h.swap23 (h.chain hf h.swap23)

theorem yx_of {f : Cantor → Cantor} (hf : H (xy f)) : H (yx f) :=
  h.chain h.swap12 (h.chain hf h.swap12)

omit h in
theorem re_add (p : Equiv.Perm ℕ) (x y : Cantor) :
    re p (x+y) = re p x + re p y := rfl

omit h in
theorem re_inv (p : Equiv.Perm ℕ) (x : Cantor) :
    re p.symm (re p x) = x := by funext n; simp [re]

theorem diag12 (e : Equiv.Perm ℕ) (he : H (xy (re e))) (hi : H (xy (re e.symm))) :
    H (dxy e) := by
  have eq : xy (re e) ∘ yx (re e.symm) ∘ xy (re e) ∘ swapXY = dxy e := by
    funext u
    simp only [Function.comp_apply, xy, yx, swapXY, dxy, re_add, re_inv, swapStep]
    rw [show re e (re e.symm u.2.1) = u.2.1 from re_inv e.symm _,
      add_comm u.2.1, cancel_right]
  rw [← eq]
  exact h.chain (h.chain (h.chain h.swap12 he) (h.yx_of hi)) he

theorem diag13 (e : Equiv.Perm ℕ) (he : H (xy (re e))) (hi : H (xy (re e.symm))) :
    H (dxz e) :=
  h.chain h.swap23 (h.chain (h.diag12 e he hi) h.swap23)

/-- Spare coordinates cancel. The word acts on the first tape alone. -/
theorem independent (a b : Equiv.Perm ℕ) (f : Cantor → Cantor)
    (ha : H (xy (re a))) (ha' : H (xy (re a.symm)))
    (hb : H (xy (re b))) (hb' : H (xy (re b.symm)))
    (eq : ∀ v n, f v n = v (a (b (a.symm (b.symm n))))) : H (first f) := by
  have e : dxz b.symm ∘ dxy a.symm ∘ dxz b ∘ dxy a = first f := by
    funext u
    simp only [Function.comp_apply, dxz, dxy, first]
    have hx : re b.symm (re a.symm (re b (re a u.1))) = f u.1 :=
      funext fun n => (eq u.1 n).symm
    rw [hx, re_inv a.symm, re_inv b.symm]
  rw [← e]
  exact h.chain (h.chain (h.chain (h.diag12 a ha ha') (h.diag13 b hb hb'))
    (h.diag12 a.symm ha' ha)) (h.diag13 b.symm hb' hb)

end Words
end Shear
end IUA41
