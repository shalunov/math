import IU1077Packing
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)

theorem length_mul (x y : G) : W.d 1 (x*y) ≤ W.d 1 x + W.d 1 y :=
  (W.d_triangle 1 x (x*y)).trans (Nat.add_le_add le_rfl
    (by simpa only [mul_one] using (W.d_left x 1 y).le))

theorem length_pow (x : G) (n : ℕ) : W.d 1 (x^n) ≤ n * W.d 1 x := by
  induction n with
  | zero => rw [pow_zero,W.d_zero.mpr rfl,Nat.zero_mul]
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (W.length_mul ..).trans (Nat.add_le_add ih le_rfl)

theorem escapes {g : G} (hg : ¬ IsOfFinOrder g) (n : ℕ) :
    ∃ i : ℕ, n ≤ W.d 1 (g^i) := by
  by_contra! h
  have := (W.ball_finite n).to_subtype
  let f : ℕ → W.ball n := fun i => ⟨g^i,by
    simpa only [inv_one,one_mul] using W.d_le.mp (h i).le⟩
  have : Finite ℕ := Finite.of_injective f (fun _ _ e =>
    injective_pow_iff_not_isOfFinOrder.mpr hg (congrArg Subtype.val e))
  exact _root_.not_finite ℕ

include hh

theorem commuting_pack {g : G} (hg : ¬ IsOfFinOrder g) {I : Type}
    (v : I → G) (hv : Injective v) (c : ∀ i, Commute (v i) g)
    {R : ℕ} (small : ∀ i, W.d 1 (v i) ≤ R) :
    Nat.card I ≤ (2*R+1) * W.width δ := by
  obtain ⟨n,hn⟩ := W.escapes hg (4*R)
  apply W.pack hh hn v hv
  · simpa only [mul_one]
  intro i
  rw [((c i).pow_right n).eq]
  simpa only [mul_one] using ((W.d_left (g^n) 1 (v i)).le.trans (small i))

/-- Count translates of disjoint rays in the centralizer. Letting
the length of each translate dominate its initial offset gives a bound
independent of the chosen starting points. -/
theorem parallel_rays {g : G} (hg : ¬ IsOfFinOrder g) {k : ℕ}
    (u : Fin k → G) (c : ∀ i, Commute (u i) g)
    (disj : ∀ i j (r s : ℕ), u i * g^r = u j * g^s → i = j) :
    k ≤ 2 * W.d 1 g * W.width δ := by
  obtain ⟨R,hR⟩ := (finite_range (fun i => W.d 1 (u i))).exists_le
  let M := (2*R+1) * W.width δ + 1
  let v : Fin k × Fin M → G := fun p => u p.1 * g^p.2.val
  have inj : Injective v := by
    rintro ⟨i,r⟩ ⟨j,s⟩ h
    change u i * g^r.val = u j * g^s.val at h
    obtain rfl := disj _ _ _ _ h
    exact Prod.ext rfl (Fin.ext (injective_pow_iff_not_isOfFinOrder.mpr hg (mul_left_cancel h)))
  have h := W.commuting_pack hh hg v inj
    (fun p => (c p.1).mul_left ((Commute.refl _).pow_left _)) (R := R + M * W.d 1 g)
    (fun p => (W.length_mul ..).trans (Nat.add_le_add (hR _ (mem_range_self p.1))
      ((W.length_pow ..).trans (Nat.mul_le_mul_right _ p.2.isLt.le))))
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at h
  have e : (2*(R+M*W.d 1 g)+1)*W.width δ + 1 = 2*W.d 1 g*W.width δ*M + M := by
    unfold M; ring
  by_contra! ne
  have b := Nat.mul_le_mul_right M (show 2*W.d 1 g*W.width δ + 1 ≤ k from ne)
  rw [Nat.succ_mul] at b
  omega

end
end IU1077.Alphabet
