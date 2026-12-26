import IU1077HeisenbergModel
set_option autoImplicit false
namespace IU1077.Cap.Development
open Function Subgroup Letter
noncomputable section
instance prime7 : Fact (Nat.Prime 7) := ⟨by decide +kernel⟩

theorem η_retract : η.comp heisenberg = η := by
  apply PresentedGroup.ext
  intro i
  change η (heisenberg (gen i)) = η (gen i)
  cases i <;> simp [second,x,y,z,onH]

theorem δ_retract : δ.comp dihedral = δ := by
  apply PresentedGroup.ext
  intro i
  change δ (dihedral (gen i)) = δ (gen i)
  cases i <;> simp [first,t,r,onD]

theorem kill_pow {n : ℕ} [NeZero n] {g : E} {i : ℕ}
    (hg : g^n = 1) (hi : (i : ZMod n) = 0) : g^i = 1 := by
  have h := congrArg ZMod.val hi
  rw [ZMod.val_natCast,ZMod.val_zero] at h
  rw [pow_eq_pow_mod i hg,h,pow_zero]

theorem η_ker (g : E) : η g = 1 ↔ heisenberg g = 1 := by
  rw [← η_retract,MonoidHom.comp_apply]
  refine ⟨fun h => ?_,fun h => by rw [h,map_one]⟩
  obtain ⟨i,j,k,hg⟩ := heisenberg_form g
  rw [hg] at h ⊢
  change η (b (i,j,k)) = 1 at h
  rw [b_coords,one_coords] at h
  have hk : (k : F) = 0 := congrArg H.u h
  have hj : (j : F) = 0 := congrArg H.v h
  have hi : 2*(i : F)-j*k = 0 := congrArg H.c h
  rw [hj,zero_mul,sub_zero] at hi
  rw [kill_pow z7 ((mul_eq_zero.mp hi).resolve_left (by decide +kernel)),
      kill_pow local_rels.2.1 hj,kill_pow local_rels.1 hk,one_mul,one_mul]

theorem δ_ker (g : E) : δ g = 1 ↔ dihedral g = 1 := by
  rw [← δ_retract,MonoidHom.comp_apply]
  refine ⟨fun h => ?_,fun h => by rw [h,map_one]⟩
  obtain ⟨i,j,hg⟩ := dihedral_form g
  rw [hg,pow_eq_pow_mod j t2] at h ⊢
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with he|he
  · rw [he,pow_zero,mul_one] at h ⊢
    simp only [r,map_pow,δ_gen,onD,rot,DihedralGroup.r_one_pow] at h
    exact kill_pow r73 (DihedralGroup.r.inj h)
  rw [he,pow_one] at h
  simp only [r,t,map_mul,map_pow,δ_gen,onD,rot,trD,DihedralGroup.r_one_pow,
    DihedralGroup.r_mul_sr] at h
  contradiction

theorem exact_seed : Seed = (δ.prod η).ker := by
  ext g
  change (dihedral g,heisenberg g) = ((1:E),1) ↔ (δ g,η g) = ((1:D),1)
  rw [Prod.mk.injEq,Prod.mk.injEq,η_ker,δ_ker]

def liftH (p : H) : E := b (((p.c+p.u*p.v)*4).val,p.v.val,p.u.val)
def liftD : D → E
  | .r i => r^i.val
  | .sr i => a i.val

theorem liftH_spec (p : H) : δ (liftH p) = 1 ∧ η (liftH p) = p := by
  constructor
  · simp [liftH,b,x,y,z,onD]
  rw [liftH,b_coords,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  ext
  · rfl
  · rfl
  dsimp
  calc
    _ = 2*4*(p.c+p.u*p.v) - p.v*p.u := by ring
    _ = _ := by rw [show (2:F)*4 = 1 by decide +kernel]; ring

theorem liftD_spec (q : D) : δ (liftD q) = q ∧ η (liftD q) = 1 := by
  cases q <;> simp [liftD,a,t,r,onD,onH,trD,rot,DihedralGroup.sr_mul_r]

theorem onto_model : Surjective (δ.prod η) := by
  rintro ⟨q,p⟩
  obtain ⟨hd,he⟩ := liftH_spec p
  obtain ⟨hd',he'⟩ := liftD_spec q
  refine ⟨liftH p * liftD q,?_⟩
  simp [hd,he,hd',he']

theorem exact_index : Seed.index = 50078 := by
  rw [exact_seed,index_ker,MonoidHom.range_eq_top.mpr onto_model,card_top,Nat.card_prod,
    size_H,DihedralGroup.nat_card]

end
end IU1077.Cap.Development
