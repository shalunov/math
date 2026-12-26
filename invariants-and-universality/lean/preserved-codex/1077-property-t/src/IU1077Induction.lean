import IU1077Kazhdan
set_option autoImplicit false
open scoped Classical
namespace IU1077.Induced
noncomputable section
open Function Subgroup
variable {G Q V : Type} [Group G] [Group Q]
variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (p : G →* Q) (hp : Surjective p)

def rep (i : Q) := (hp i).choose
@[simp] theorem rep_eq (i : Q) : p (rep p hp i) = i := (hp i).choose_spec

def k (g : G) (i : Q) : p.ker :=
  ⟨(rep p hp i)⁻¹ * g * rep p hp ((p g)⁻¹*i),by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,rep_eq,rep_eq]
    group⟩

theorem k_mul (g h : G) (i : Q) :
    k p hp (g*h) i = k p hp g i * k p hp h ((p g)⁻¹*i) := by
  apply Subtype.ext
  simp [k,mul_assoc]

@[simp] theorem k_one (i : Q) : k p hp 1 i = 1 := by
  apply Subtype.ext
  simp [k]

abbrev Fiber (Q V : Type) := PiLp 2 (fun _ : Q => V)
variable (ρ : p.ker →* V ≃ₗᵢ[ℂ] V)
include hp in
def act (g : G) (a : Fiber Q V) : Fiber Q V :=
  WithLp.toLp 2 fun i => ρ (k p hp g i) (a.ofLp ((p g)⁻¹*i))

theorem act_mul (g h : G) (a : Fiber Q V) :
    act p hp ρ (g*h) a = act p hp ρ g (act p hp ρ h a) := by
  apply PiLp.ext
  intro i
  simp [act,k_mul,mul_assoc]

theorem act_one (a : Fiber Q V) : act p hp ρ 1 a = a := by
  apply PiLp.ext
  intro i
  simp [act]

variable [Fintype Q]

def induce : G →* Fiber Q V ≃ₗᵢ[ℂ] Fiber Q V where
  toFun g := {
    toLinearEquiv := {
      toFun := act p hp ρ g
      invFun := act p hp ρ g⁻¹
      left_inv := fun a => by rw [← act_mul,inv_mul_cancel,act_one]
      right_inv := fun a => by rw [← act_mul,mul_inv_cancel,act_one]
      map_add' := by
        intro a b
        apply PiLp.ext
        intro i
        simp [act]
      map_smul' := by
        intro c a
        apply PiLp.ext
        intro i
        simp [act] }
    norm_map' := by
      intro a
      change ‖act p hp ρ g a‖ = ‖a‖
      rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2 a]
      congr 1
      simp only [act,WithLp.ofLp_toLp,LinearIsometryEquiv.norm_map]
      exact Equiv.sum_comp (Equiv.mulLeft (p g)⁻¹) (fun i => ‖a.ofLp i‖^2) }
  map_one' := LinearIsometryEquiv.ext (act_one p hp ρ)
  map_mul' g h := LinearIsometryEquiv.ext (act_mul p hp ρ g h)

theorem induce_apply (g : G) (a : Fiber Q V) (i : Q) :
    ((induce p hp ρ) g a).ofLp i = ρ (k p hp g i) (a.ofLp ((p g)⁻¹*i)) := rfl

theorem fixed {a : Fiber Q V} (ha : a ≠ 0) (hi : ∀ g, induce p hp ρ g a = a) :
    ∃ v : V, v ≠ 0 ∧ ∀ h, ρ h v = v := by
  have hex : ∃ i, a.ofLp i ≠ 0 := by
    by_contra! h
    exact ha (PiLp.ext h)
  obtain ⟨i,hn⟩ := hex
  refine ⟨a.ofLp i,hn,fun h => ?_⟩
  let g := rep p hp i * h.val * (rep p hp i)⁻¹
  have pg : p g = 1 := by simp [g,MonoidHom.mem_ker.mp h.property]
  have kg : k p hp g i = h := by
    apply Subtype.ext
    change (rep p hp i)⁻¹ * g * rep p hp ((p g)⁻¹*i) = h.val
    rw [pg,inv_one,one_mul]
    unfold g
    group
  have e := congrArg (fun b : Fiber Q V => b.ofLp i) (hi g)
  change (induce p hp ρ g a).ofLp i = _ at e
  rw [induce_apply,kg,pg,inv_one,one_mul] at e
  exact e

end
end IU1077.Induced
