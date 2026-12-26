import IU1077CyclicAverage
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace IU1077.Cap
noncomputable section
open Function
def Awords := cyc r 73 ++ (cyc r 73).map (t * ·)
def Bwords := vertices.map b
def Twords := refls.map a
def Swords := spokes.map b

theorem A_len : Awords.length = 146 := by simp [Awords]
theorem B_len : Bwords.length = 343 := by decide +kernel
theorem T_len : Twords.length = 9 := rfl
theorem S_line : Swords = lines.flatMap (fun i => cyc (b i) 7) := by
  simp [Swords,spokes,List.map_flatMap,List.map_map,comp_def,cyc,b_pow]

theorem cross_map {α β γ : Type} (l : List α) (s : List β) (f : α → E) (g : β → E)
    (k : α → β → γ) (d : γ → E) (he : ∀ i j, f i * g j = d (k i j)) :
    cross (· * ·) (l.map f) (s.map g) = (cross k l s).map d := by
  simp only [cross,List.flatMap_map,List.map_flatMap,List.map_map,comp_def,he]

theorem T_convolve : (cross (· * ·) Twords Twords).Perm (List.replicate 8 1 ++ cyc r 73) := by
  rw [Twords,cross_map _ _ a a _ _ a_mul]
  simpa only [List.map_append,List.map_replicate,pow_zero,cyc] using diff_table.map (r^·)

theorem S_convolve : (cross (· * ·) Swords Swords).Perm
    (copies 14 Swords ++ copies 9 Bwords) := by
  rw [Swords,cross_map _ _ b b _ _ b_mul]
  simpa only [List.map_append,copies,List.map_flatten,List.map_replicate,Bwords] using
    quad_table.map b

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (ρ : E →* V ≃ₗᵢ[ℝ] V)
def Ax (v : V) := ρ r v = v ∧ ρ t v = v
def Bx (v : V) := ρ x v = v ∧ ρ y v = v ∧ ρ z v = v
theorem all_A {v : V} (h : Ax ρ v) : Fixed ρ Awords v := by
  intro g hg
  rcases List.mem_append.mp hg with he|he
  · exact cyc_all ρ h.1 _ _ he
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
  rw [act_mul,cyc_all ρ h.1 _ _ hk,h.2]

theorem all_b {v : V} (h : Bx ρ v) (g : Coord) : ρ (b g) v = v := by
  rw [b,act_mul,act_mul,fixed_pow ρ h.1,fixed_pow ρ h.2.1,fixed_pow ρ h.2.2]
theorem all_B {v : V} (h : Bx ρ v) : Fixed ρ Bwords v := by
  intro g hg
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
  exact all_b ρ h j

theorem rotated {v : V} (h : ρ r v = v) : ρ r (ρ t v) = ρ t v := by
  have htr : r*t = t*r^72 := by
    rw [tr,show 72*72 = 1+73*71 by rfl,pow_add,pow_mul,r73,one_pow,mul_one,pow_one]
  rw [← act_mul,htr,act_mul,fixed_pow ρ h]

theorem A_fixed (v : V) : Ax ρ (avg ρ Awords v) := by
  have hfix := cyc_fixed ρ r73 v
  rw [avg,Awords,total_append,← total_left]
  constructor
  · rw [map_smul,map_add,hfix,rotated ρ hfix]
  rw [map_smul,map_add,← act_mul,← pow_two,t2,act_one,add_comm]

theorem B_fixed (v : V) : Bx ρ (avg ρ Bwords v) := by
  have hh (i : Coord) (hi : i = Xc ∨ i = Yc ∨ i = Zc) :
      ρ (b i) (avg ρ Bwords v) = avg ρ Bwords v := by
    apply avg_left
    simpa only [Bwords,List.map_map,comp_def,b_mul] using (left_coord i hi).map b
  exact ⟨by rw [← bx]; exact hh Xc (Or.inl rfl),
    by rw [← byc]; exact hh Yc (Or.inr (Or.inl rfl)),
    by rw [← bz]; exact hh Zc (Or.inr (Or.inr rfl))⟩

theorem A_orth (u v : V) (h : Ax ρ v) : ⟪avg ρ Awords u,v⟫ = ⟪u,v⟫ :=
  avg_orth _ (by rw [A_len]; decide) _ _ (all_A ρ h)
theorem B_orth (u v : V) (h : Bx ρ v) : ⟪avg ρ Bwords u,v⟫ = ⟪u,v⟫ :=
  avg_orth _ (by rw [B_len]; decide) _ _ (all_B ρ h)

end
end IU1077.Cap
