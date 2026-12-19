module
public import GenericEquation
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

open MvPolynomial
variable {X L : Type} [TopologicalSpace X] [Field L] [Algebra ℂ L]
  {n : ℕ} {x : Fin n → L}

/-- A meromorphic realization of the additive function field. The
operations are identities of punctured germs. No torus equation or
exponential solution is part of this data. -/
structure FunctionCurve (X L : Type) [TopologicalSpace X] [Field L] [Algebra ℂ L]
    (x : Fin n → L) extends Parameters X where
  ev : L → X → ℂ
  mer : ∀ a f, MeromorphicAt (ev f ∘ u a) 0
  const : ∀ a (c : ℂ), ∀ᶠ b in 𝓝[≠] a, ev (algebraMap ℂ L c) b = c
  plus : ∀ a f g, ∀ᶠ b in 𝓝[≠] a, ev (f+g) b = ev f b + ev g b
  times : ∀ a f g, ∀ᶠ b in 𝓝[≠] a, ev (f*g) b = ev f b * ev g b
  simple : ∀ a, ∃ s ∈ 𝓝[≠] (0:ℂ), InjOn (fun z i => ev (x i) (u a z)) s

def Realized (x : Fin n → L) :=
  ∃ (X : Type) (_ : TopologicalSpace X), CompactSpace X ∧ T1Space X ∧ ConnectedSpace X ∧
    Nonempty (FunctionCurve X L x)

namespace FunctionCurve

variable (M : FunctionCurve X L x)

theorem unit (a : X) {f : L} (hf : f ≠ 0) : UnitGerm (M.ev f ∘ M.u a) := by
  have hone := M.const a 1
  rw [map_one] at hone
  have hm := M.times a f f⁻¹
  rw [mul_inv_cancel₀ hf] at hm
  have h : ∀ᶠ b in 𝓝[≠] a, M.ev f b ≠ 0 := by
    filter_upwards [hone,hm] with b hb hm'
    intro he
    rw [hb,he,zero_mul] at hm'
    exact one_ne_zero hm'
  rw [← M.at_zero a,eventually_map] at h
  exact ⟨M.mer a _,h⟩

/-- The torus variable is left free inside the codomain of the germ.
Consequently every exceptional neighborhood is uniform in that variable. -/
abbrev LocalRing (a : X) (n : ℕ) := Germ (𝓝[≠] a) (Vec n → ℂ)
def lift (n : ℕ) (a : X) : L →+* LocalRing a n where
  toFun f := ↑(fun b (_ : Vec n) => M.ev f b)
  map_one' := by
    have h := M.const a 1
    rw [map_one] at h
    apply Germ.coe_eq.mpr
    filter_upwards [h] with b hb
    exact funext fun _ => hb
  map_zero' := by
    have h := M.const a 0
    rw [map_zero] at h
    apply Germ.coe_eq.mpr
    filter_upwards [h] with b hb
    exact funext fun _ => hb
  map_add' f g := by
    apply Germ.coe_eq.mpr
    filter_upwards [M.plus a f g] with b hb
    exact funext fun _ => hb
  map_mul' f g := by
    apply Germ.coe_eq.mpr
    filter_upwards [M.times a f g] with b hb
    exact funext fun _ => hb

def Y (a : X) (i : Fin n) : LocalRing a n := ↑(fun (_ : X) (y : Vec n) => y i)
def atGerm (a : X) : MvPolynomial (Fin n) L →+* LocalRing a n :=
  eval₂Hom (M.lift n a) (Y a)

def value (b : X) (G : MvPolynomial (Fin n) L) (y : Vec n) :=
  ∑ d ∈ G.support, M.ev (G.coeff d) b * ∏ i ∈ d.support, y i ^ d i

theorem atGerm_eq (a : X) (G : MvPolynomial (Fin n) L) :
    M.atGerm a G = ↑(fun b => M.value b G) := by
  let H := Germ.coeRingHom (R := Vec n → ℂ) (𝓝[≠] a)
  have he : (fun b => M.value b G) =
      ∑ d ∈ G.support, (fun b (_ : Vec n) => M.ev (G.coeff d) b) *
        ∏ i ∈ d.support, (fun (_ : X) (y : Vec n) => y i) ^ d i := by
    funext b y
    simp only [value,Finset.sum_apply,Pi.mul_apply,Finset.prod_apply,Pi.pow_apply]
  change eval₂ (M.lift n a) (Y a) G = H _
  rw [eval₂_eq,he,map_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [map_mul,map_prod]
  simp only [map_pow]
  rfl
end FunctionCurve
end EAC.ResultI
end
