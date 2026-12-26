import IU1077CapProperty
import IU1077LiftFinite
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap
noncomputable section
open Function Subgroup

/-- The nine additional local groups and the two large vertex groups
are actual subgroups of the five-generator presentation. -/
def Local (H : Subgroup E) :=
  H = dihedral.range ∨ H = heisenberg.range ∨
    ∃ p ∈ lines.zip refls, H = closure {b p.1,a p.2}

theorem two_form {s q g : E} (hc : Commute s q) (hg : g ∈ closure {s,q}) :
    ∃ i j : ℤ, g = s^i * q^j := by
  induction hg using closure_induction with
  | mem g h =>
    rcases h with h|h
    · exact ⟨1,0,by simp [show g = s from h]⟩
    exact ⟨0,1,by simp [show g = q from h]⟩
  | one => exact ⟨0,0,by simp⟩
  | mul g h _ _ u v =>
    obtain ⟨i,j,rfl⟩ := u
    obtain ⟨k,l,rfl⟩ := v
    refine ⟨i+k,j+l,?_⟩
    rw [zpow_add,zpow_add,← mul_assoc (s^i * q^j),mul_assoc (s^i),
      (hc.zpow_zpow k j).symm.eq]
    simp only [mul_assoc]
  | inv g _ h =>
    obtain ⟨i,j,rfl⟩ := h
    exact ⟨-i,-j,by rw [(hc.zpow_zpow i j).eq,mul_inv_rev,zpow_neg,zpow_neg]⟩

theorem split_local {H : Subgroup E} (h : Local H) {g : E} (hg : g ∈ H) :
    g = heisenberg g * dihedral g := by
  rcases h with rfl|rfl|⟨⟨i,j⟩,hij,rfl⟩
  · obtain ⟨l,rfl⟩ := hg
    obtain ⟨i,j,he⟩ := dihedral_form l
    rw [he]
    simp [r,t,first,second]
  · obtain ⟨l,rfl⟩ := hg
    obtain ⟨i,j,k,he⟩ := heisenberg_form l
    rw [he]
    simp [x,y,z,first,second]
  obtain ⟨k,l,rfl⟩ := two_form (mixed _ hij) hg
  simp [b,a,r,t,x,y,z,first,second]

theorem no_local_kernel {g : E} (hg : g ∈ Seed) (l : E)
    {H : Subgroup E} (hh : Local H) (hx : l*g*l⁻¹ ∈ H) : g = 1 := by
  have he := split_local hh hx
  have hker : product (l*g*l⁻¹) = 1 := by
    rw [map_mul,map_mul,map_inv,MonoidHom.mem_ker.mp hg,mul_one,mul_inv_cancel]
  have ha : dihedral (l*g*l⁻¹) = 1 := congrArg Prod.fst hker
  have hb : heisenberg (l*g*l⁻¹) = 1 := congrArg Prod.snd hker
  rw [ha,hb,mul_one] at he
  exact mul_left_cancel (a := l) (by rw [mul_one]; exact eq_of_mul_inv_eq_one he)

theorem seed_quotient_property (c : Choices seedWords) : Kazhdan c.tower.Limit :=
  c.tower.transport kernel_property

end
end IU1077.Cap
