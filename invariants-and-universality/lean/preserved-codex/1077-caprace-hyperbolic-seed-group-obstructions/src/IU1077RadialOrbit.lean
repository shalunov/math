import IU1077RadialProduct
import IU1077ChamberOrders
import IU1077WordMetric
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Cap.Development.Radial
noncomputable section
open Straight Straight.Ray Function Subgroup

open Set
def tr (g : E) : Pt → Pt
  | .inl c => .inl (g • c)
  | .inr c => .inr (g • c)

theorem tr_va (g h) : tr g (va h) = va (g*h) := rfl
theorem tr_vb (g h) : tr g (vb h) = vb (g*h) := rfl

theorem Nbr.tr {x y} (a : Nbr x y) (g : E) : Nbr (Radial.tr g x) (Radial.tr g y) := by
  obtain ⟨d,rfl,rfl⟩ := a
  cases d with
  | ab h => exact ⟨ab (g*h),rfl,rfl⟩
  | ba h => exact ⟨ba (g*h),rfl,rfl⟩
  | bb i c =>
    obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective c
    change Nbr (Radial.tr g (base (bb i (tag i h)))) (Radial.tr g (base (J (bb i (tag i h)))))
    rw [Jbb,base_bb,base_bb,tr_vb,tr_vb]
    exact ⟨bb i (tag i (g*h)),base_bb ..,by rw [Jbb,base_bb,Straight.flip,Straight.flip,mul_assoc]⟩

theorem Steps.tr {m x y} (a : Steps x y m) (g : E) :
    Steps (Radial.tr g x) (Radial.tr g y) m := by
  induction a with
  | nil => exact .nil _
  | cons p _ ih => exact .cons (p.tr _) ih

theorem tr_gap (g x y) : gap (tr g x) (tr g y) = gap x y := by
  have e (u) : tr g⁻¹ (tr g u) = u := by cases u <;> simp [tr]
  have h := ((short (tr g x) (tr g y)).tr g⁻¹).bound
  rw [e,e] at h
  exact le_antisymm ((short x y).tr g).bound h

theorem finite_star (u : Pt) : {v | Nbr u v}.Finite := by
  obtain ⟨h,e⟩ := chartPt u
  let : Finite V.a.K := Nat.finite_of_card_ne_zero (Incidence.card_first.trans_ne (by decide))
  let : Finite V.b.K := Nat.finite_of_card_ne_zero (Incidence.card_second.trans_ne (by decide))
  rcases e with rfl|rfl
  · apply (finite_range (fun a : V.a.K => vb (h*a.val))).subset
    rintro _ ⟨d,hd,rfl⟩
    cases d with
    | ba | bb => cases hd
    | ab g =>
      refine ⟨⟨h⁻¹*g,QuotientGroup.eq.mp (Sum.inl.inj hd.symm)⟩,?_⟩
      change vb (h*(h⁻¹*g)) = vb g
      rw [mul_inv_cancel_left]
  apply ((finite_range (fun b : V.b.K => va (h*b.val))).union
    (finite_range (fun p : V.b.K × Slot => vb (Straight.flip (h*p.1.val) p.2)))).subset
  rintro _ ⟨d,hd,rfl⟩
  cases d with
  | ab => cases hd
  | ba g =>
    left
    refine ⟨⟨h⁻¹*g,QuotientGroup.eq.mp (Sum.inr.inj hd.symm)⟩,?_⟩
    change va (h*(h⁻¹*g)) = va g
    rw [mul_inv_cancel_left]
  | bb i c =>
    right
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective c
    change base (bb i (tag i g)) = vb h at hd
    rw [base_bb] at hd
    refine ⟨(⟨h⁻¹*g,QuotientGroup.eq.mp (Sum.inr.inj hd.symm)⟩,i),?_⟩
    change vb (Straight.flip (h*(h⁻¹*g)) i) = base (J (bb i (tag i g)))
    rw [mul_inv_cancel_left,Jbb,base_bb]

theorem finite_ball (x : Pt) (n : ℕ) : {v | gap x v ≤ n}.Finite := by
  induction n with
  | zero =>
    exact (finite_singleton x).subset (fun v h => (eq_zero (Nat.eq_zero_of_le_zero h)).symm)
  | succ n ih =>
    apply ((finite_singleton x).union (ih.biUnion (fun v _ => finite_star v))).subset
    intro y hy
    change gap x y ≤ n+1 at hy
    by_cases h : gap y x = 0
    · exact Or.inl (eq_zero h)
    obtain ⟨v,a,b⟩ := peel (Nat.pos_of_ne_zero h)
    rw [sym v x,sym y x] at b
    exact Or.inr (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨by change gap x v ≤ n; omega,a.symm⟩⟩)

def orbit (g : Seed) := va g.val
theorem faithful : Injective orbit := by
  intro u v e
  have he : u.val⁻¹*v.val ∈ V.a.K := QuotientGroup.eq.mp (Sum.inl.inj e)
  have k := no_local_kernel (Seed.mul_mem (Seed.inv_mem u.property) v.property) (1:E) V.a.loc
    (by simpa using he)
  exact Subtype.ext (inv_mul_eq_one.mp k)

theorem dense : ∃ C : ℕ, ∀ x : Pt, ∃ g, gap x (orbit g) ≤ C := by
  let : Finite Q := Nat.finite_of_card_ne_zero (size_Q.trans_ne (by decide))
  choose rep hr using onto_ρ
  obtain ⟨n,hn⟩ := (finite_range (fun q => gap (va (rep q)) (va 1))).exists_le
  refine ⟨n+1,fun x => ?_⟩
  obtain ⟨h,e⟩ := chartPt x
  let u := rep (ρ h)
  let g : Seed := ⟨h*u⁻¹,(mem_seed _).mpr (by rw [map_mul,map_inv,show ρ u = ρ h from hr _,mul_inv_cancel])⟩
  have b : gap (va h) (orbit g) ≤ n := by
    have t := tr_gap g.val (va u) (va 1)
    rw [tr_va,tr_va,mul_one,show g.val*u = h from inv_mul_cancel_right ..] at t
    exact t.le.trans (hn _ (mem_range_self (ρ h)))
  refine ⟨g,?_⟩
  rcases e with rfl|rfl
  · omega
  have a : Nbr (vb h) (va h) := ⟨ba h,rfl,rfl⟩
  have := a.bound
  have := tri (vb h) (va h) (orbit g)
  omega

end
end IU1077.Cap.Development.Radial
