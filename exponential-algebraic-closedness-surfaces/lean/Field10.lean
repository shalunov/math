module
public import Diff10
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Path
open Local

/-- The scalar property used below is supplied from Pass 9's p = 1 input. -/
class Tame : Prop where
  unary : Unary

abbrev Raw (a : ℝ) := Germ (𝓝[>] a) ℂ
def raw (a : ℝ) (f : ℝ → ℂ) : Raw a := Germ.ofFun f

def ringAt (a : ℝ) : Subring (Raw a) where
  carrier := {x | ∃ f, Read f ∧ raw a f = x}
  zero_mem' := ⟨_,Read.const 0,rfl⟩
  one_mem' := ⟨_,Read.const 1,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.add hg,rfl⟩
  neg_mem' := by
    rintro _ ⟨f,hf,rfl⟩
    exact ⟨_,hf.neg,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    exact ⟨_,hf.mul hg,rfl⟩

abbrev H (a : ℝ) := ↥(ringAt a)
variable {a : ℝ} {f g : ℝ → ℂ}

def invH (x : H a) : H a := ⟨x.val⁻¹,by
  obtain ⟨f,hf,he⟩ := x.property
  exact ⟨_,hf.inv,congrArg Inv.inv he⟩⟩

theorem raw_eq : raw a f = raw a g ↔ f =ᶠ[𝓝[>] a] g := Germ.coe_eq

theorem invert [Tame] (x : H a) (hx : x ≠ 0) : x * invH x = 1 := by
  obtain ⟨f,hf,he⟩ := x.property
  have hp : Simple (fun t => f t = 0) := by
    intro α U t ht
    exact hf ht (.const 0)
  rcases Simple.decideRight (P := fun t => f t = 0) Tame.unary hp a with h|h
  · exact (hx (Subtype.ext (he.symm.trans ((raw_eq (g := fun _ => 0)).mpr h)))).elim
  apply Subtype.ext
  change x.val * x.val⁻¹ = 1
  rw [← he]
  exact (raw_eq (f := fun t => f t * (f t)⁻¹) (g := fun _ => 1)).mpr
    (h.mono fun _ hn => mul_inv_cancel₀ hn)

instance fieldAt [Tame] (a : ℝ) : Field (H a) where
  __ := (inferInstance : CommRing (H a))
  inv := invH
  inv_zero := Subtype.ext (show raw a (fun _ => (0:ℂ)⁻¹) = raw a (fun _ => 0) by simp)
  mul_inv_cancel := invert
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

def constants (a : ℝ) : ℂ →+* H a where
  toFun c := ⟨raw a (fun _ => c),_,Read.const c,rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

instance algebraAt (a : ℝ) : Algebra ℂ (H a) := (constants a).toAlgebra
instance charAt (a : ℝ) : CharZero (H a) :=
  ⟨fun m n h => Nat.cast_injective (R := ℂ) ((constants a).injective (by simpa only [map_natCast] using h))⟩

def Rep (x : H a) (f : ℝ → ℂ) := x.val = raw a f

theorem realize (x : H a) : ∃ f, Read f ∧ Rep x f := by
  obtain ⟨f,hf,he⟩ := x.property
  exact ⟨f,hf,he.symm⟩

variable {x y : H a}
theorem Rep.eq (hx : Rep x f) (hy : Rep y g) : x = y ↔ f =ᶠ[𝓝[>] a] g := by
  rw [← raw_eq,← hx,← hy]
  exact Subtype.ext_iff
theorem Rep.add (hx : Rep x f) (hy : Rep y g) : Rep (x+y) (fun t => f t + g t) :=
  congrArg₂ (·+·) hx hy
theorem Rep.mul (hx : Rep x f) (hy : Rep y g) : Rep (x*y) (fun t => f t * g t) :=
  congrArg₂ (·*·) hx hy
theorem Rep.sub (hx : Rep x f) (hy : Rep y g) : Rep (x-y) (fun t => f t - g t) :=
  congrArg₂ (·-·) hx hy
theorem Rep.div [Tame] (hx : Rep x f) (hy : Rep y g) : Rep (x/y) (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hx.mul (g := fun t => (g t)⁻¹) (congrArg Inv.inv hy)
theorem constRep (a : ℝ) (c : ℂ) : Rep (algebraMap ℂ (H a) c) (fun _ => c) := rfl
end EAC.ResultI.Count.HP.Path
end
