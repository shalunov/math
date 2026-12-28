module

public import Separate
public import Avoid

/-!
Integer sites and anisotropic widths. All rounding is toward negative
infinity, also for negative inputs. Distances in the lattice are
measured coordinate by coordinate.
-/
@[expose] public section
noncomputable section
namespace Weiss.Box
open Classical Set

variable {d e h k L a b : ℕ} {i : Fin d} {x y z : Vec d}

abbrev Width (d : ℕ) := Fin d → ℕ

def Near (L : ℕ) (x y : Vec d) := ∀ i, (x i-y i).natAbs ≤ L
def cube (L : ℕ) (x : Vec d) := {y | Near L y x}

theorem Near.refl (x : Vec d) (a : ℕ) : Near a x x := by intro i; simp
theorem Near.symm (p : Near a x y) : Near a y x := fun i => by have := p i; omega
theorem Near.mono (p : Near a x y) (h : a ≤ b) : Near b x y := fun i => (p i).trans h
theorem Near.trans (p : Near a x y) (q : Near b y z) : Near (a+b) x z :=
  fun i => by have := p i; have := q i; omega

theorem Size.near (p : Size a x) : Near a x 0 := fun i => by simpa using p i
theorem Near.size (p : Near a x 0) : Size a x := fun i => by simpa using p i

theorem cube_bound (L : ℕ) (x : Vec d) : AtMost (cube L x) ((2*L+1)^d) := by
  let f (y : Vec d) (i : Fin d) := (y i - x i + L).toNat
  let g (y : Vec d) (i : Fin d) : Fin (2*L+1) :=
    ⟨f y i % (2*L+1),Nat.mod_lt _ (by omega)⟩
  have eq (y : Vec d) (hy : y ∈ cube L x) (i : Fin d) :
      ((g y i).val : ℤ) = y i - x i + L := by
    have v : (y i - x i).natAbs ≤ L := hy i
    change ((f y i % (2*L+1) : ℕ) : ℤ) = _
    rw [Nat.mod_eq_of_lt (by unfold f; omega)]
    unfold f
    omega
  have inj : InjOn g (cube L x) := by
    intro y hy z hz h
    funext i
    have v := eq y hy i
    rw [h,eq z hz i] at v
    omega
  have sub : MapsTo g (cube L x) univ := fun _ _ => mem_univ _
  refine ⟨Finite.of_injOn sub inj (toFinite _),?_⟩
  simpa only [ncard_univ,Nat.card_fun,Nat.card_fin] using
    ncard_le_ncard_of_injOn g sub inj (toFinite _)

theorem size_bound (d L : ℕ) : AtMost {x : Vec d | Size L x} ((2*L+1)^d) :=
  (cube_bound L 0).sub fun _ h => Size.near h

def site (w : Width d) (x : Vec d) : Vec d := fun i => x i / w i
def block (L : ℕ) (x : Vec d) : Vec d := site (fun _ => L) x

variable {w : Width d}

theorem Size.site (p : Size a x) (w : Width d) : Size a (Box.site w x) :=
  fun i => (Int.natAbs_ediv_le_natAbs _ _).trans (p i)

theorem div_bound {u v : ℤ} {w : ℕ} (p : 0 < w) (h : (u-v).natAbs ≤ w) :
    (u / w - v / w).natAbs ≤ 1 := by
  have t : (0:ℤ) < w := by exact_mod_cast p
  have l (x y : ℤ) (e : x ≤ y+w) : x / w ≤ y / w + 1 := by
    have s := Int.ediv_le_ediv t e
    rwa [Int.add_ediv_of_dvd_right (dvd_refl _),Int.ediv_self t.ne'] at s
  have a := l u v (by omega)
  have b := l v u (by omega)
  omega

theorem nearSite (p : ∀ i, 0 < w i) (h : ∀ i, (x i-y i).natAbs ≤ w i) :
    Near 1 (site w x) (site w y) := fun i => div_bound (p i) (h i)

theorem Near.block (p : Near a x y) (h : 0 < L) (e : a ≤ L) :
    Near 1 (Box.block L x) (Box.block L y) :=
  nearSite (fun _ => h) ((p.mono e))

theorem fromSite {u v : ℤ} {w : ℕ} (p : 0 < w) (h : (u/w-v/w).natAbs ≤ L) :
    (u-v).natAbs ≤ (L+1)*w := by
  have t : (0:ℤ) < w := by exact_mod_cast p
  have t₁ := Int.ediv_mul_add_emod u w
  have t₂ := Int.ediv_mul_add_emod v w
  have v₁ := Int.emod_nonneg u t.ne'
  have v₂ := Int.emod_nonneg v t.ne'
  have l₁ := Int.emod_lt_of_pos u t
  have l₂ := Int.emod_lt_of_pos v t
  have a := Int.mul_le_mul_of_nonneg_right (show u/w-v/w ≤ (L:ℤ) by omega) t.le
  have b := Int.mul_le_mul_of_nonneg_right (show v/w-u/w ≤ (L:ℤ) by omega) t.le
  rw [_root_.sub_mul] at a b
  rw [Nat.succ_mul]
  have e : (L:ℤ)*w = ((L*w:ℕ):ℤ) := (Int.natCast_mul _ _).symm
  omega

theorem blockStep (p : 0 < L) (h : Near a (block L x) (block L y)) :
    Near ((a+1)*L) x y := fun i => fromSite p (h i)

theorem siteError {u : ℤ} {b : ℕ} (p : 0 < b) :
    |(u:ℚ)/(b:ℚ) - ((u/b:ℤ):ℚ)| ≤ 1 := by
  have t : (0:ℤ) < b := by exact_mod_cast p
  have l := Int.ediv_mul_le u t.ne'
  have e := (Int.ediv_le_iff_le_mul t).mp (le_refl (u / b))
  have l' : ((u/b:ℤ):ℚ)*b ≤ (u:ℚ) := by exact_mod_cast l
  have e' : (u:ℚ) < ((u/b:ℤ):ℚ)*b+b := by exact_mod_cast e
  have q : (0:ℚ) < b := by exact_mod_cast p
  have le := (le_div_iff₀ q).mpr l'
  have up : (u:ℚ)/b ≤ ((u/b:ℤ):ℚ)+1 := (div_le_iff₀ q).mpr (by linarith)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def ModTag (x : Vec d) : Vec d := fun i => x i % 8

theorem tag_size (x : Vec d) : Size 8 (ModTag x) := fun i => by unfold ModTag; omega

theorem different (p : ModTag x = ModTag y) (q : x ≠ y) :
    ∃ i, 8 ≤ (x i-y i).natAbs := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp q
  have a := congrFun p i
  unfold ModTag at a
  exact ⟨i,by omega⟩

end Weiss.Box
