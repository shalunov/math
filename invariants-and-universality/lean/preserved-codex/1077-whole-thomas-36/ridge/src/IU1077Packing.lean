import IU1077LongCorridor
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
open scoped Classical
namespace IU1077.Alphabet
noncomputable section
open Function Subgroup Set

variable {G : Type} [Group G] (W : Alphabet G) {δ : ℕ} (hh : W.FourPoint δ)

def width (δ : ℕ) := Nat.card (W.ball (6*δ))
include hh

/-- Uniform bound on the number of group elements that move the two
ends of a long segment by at most R. No commutation hypothesis. -/
theorem pack {a b : G} {R : ℕ} (far : 4*R ≤ W.d a b)
    {I : Type} (v : I → G) (hv : Injective v)
    (ha : ∀ i, W.d a (v i * a) ≤ R) (hb : ∀ i, W.d b (v i * b) ≤ R) :
    Nat.card I ≤ (2*R+1) * W.width δ := by
  obtain ⟨m,u,w⟩ := W.geodesic a b (2*R) (W.d a b - 2*R) (by omega)
  let r (i : I) := W.d a (v i * m)
  have bound (i : I) : R ≤ r i ∧ r i ≤ 3*R := by
    have p := W.d_triangle a (v i * a) (v i * m)
    have q := W.d_triangle (v i * a) a (v i * m)
    rw [W.d_symm (v i * a) a] at q
    rw [W.d_left,u] at p q
    have := ha i
    unfold r; omega
  have within (i : I) : r i + W.d (v i * m) b ≤ W.d a b + 4*δ := by
    exact W.corridor hh (ha i) (hb i) (by simp only [W.d_left]; omega)
      (by rw [W.d_left,u]) (by rw [W.d_left,w]; omega)
  choose atD haD hbD using (fun t (h : t ≤ W.d a b) =>
    W.geodesic a b t (W.d a b-t) (by omega))
  have ok (i) : r i ≤ W.d a b := by have := bound i; omega
  let p (i) := atD _ (ok i)
  have near (i) : W.d (p i) (v i * m) ≤ 6*δ := by
    have q : W.d a (p i) = r i := haD _ (ok i)
    have t : W.d (p i) b = W.d a b - r i := hbD _ (ok i)
    have l := ok i
    simpa only [zero_add] using W.terrain hh (x := a) (y := b) (k := 0)
      (p := p i) (q := v i * m) (by omega) (within i) (by rw [q]; exact le_rfl)
      (by rw [q]; exact le_rfl)
  let code (i : I) : Fin (2*R+1) × W.ball (6*δ) :=
    (⟨r i - R,by have := bound i; omega⟩,⟨_,W.d_le.mp (near i)⟩)
  have : Finite (W.ball (6*δ)) := (W.ball_finite _).to_subtype
  unfold width
  rw [← Nat.card_fin (n := 2*R+1),← Nat.card_prod]
  apply Nat.card_le_card_of_injective code
  intro i j h
  have t : r i - R = r j - R := congrArg (fun x => x.1.val) h
  have u' : (p i)⁻¹ * (v i*m) = (p j)⁻¹ * (v j*m) := congrArg (fun x => x.2.val) h
  have e : r i = r j := by have := bound i; have := bound j; omega
  have f : p i = p j := by unfold p; simp only [e]
  rw [f] at u'
  exact hv (mul_right_cancel (mul_left_cancel u'))

end
end IU1077.Alphabet
