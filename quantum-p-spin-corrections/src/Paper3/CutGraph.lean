module

public import Paper3.Crossings
@[expose] public section

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory
namespace Paper3.Cut
variable {p n : ℕ} {t : ℝ}
open scoped Classical
local notation "d" => High.dist
variable {A : Spin n → Prop} {x y z : Spin n} {k m : ℕ}

def reach (A : Spin n → Prop) (x y : Spin n) :=
  ∃ (L : ℕ) (f : ℕ → Spin n), f 0 = x ∧ f L = y ∧ (∀ j, j ≤ L → A (f j)) ∧
    ∀ j, j < L → d (f j) (f (j+1)) ≤ 2
def narrow (A : Spin n → Prop) (r : ℕ) :=
  ∀ x y, reach A x y → d x y < r

theorem step_iff (hx : A x) (hy : A y) : d x y ≤ 2 ↔ x = y ∨ conflict A x y := by
  refine ⟨fun h => or_iff_not_imp_left.mpr fun ne => ⟨hx,hy,ne,h⟩,?_⟩
  rintro (rfl|h)
  · simp [d_self]
  exact h.2.2.2

theorem refl (h : A x) : reach A x x :=
  ⟨0,fun _ => x,rfl,rfl,fun _ _ => h,fun _ h => by omega⟩

theorem extend (h : reach A x y) (hz : A z) (hs : d y z ≤ 2) : reach A x z := by
  obtain ⟨L,f,rfl,rfl,ha,hf⟩ := h
  refine ⟨L+1,fun j => if j ≤ L then f j else z,by simp,by simp,?_,?_⟩
  · intro j _
    dsimp only
    split
    next h => exact ha j h
    exact hz
  intro j hj
  dsimp only
  rw [if_pos (by omega : j ≤ L)]
  by_cases he : j = L
  · subst j; simpa using hs
  rw [if_pos (by omega : j+1 ≤ L)]
  exact hf _ (by omega)

def cluster (A : Spin n → Prop) (z : Spin n) : Set (Spin n) :=
  {y | ∃ x, reach A y x ∧ d x z ≤ 1}
def root (A : Spin n → Prop) (z : Spin n) := Classical.epsilon (cluster A z)
def shell (A : Spin n → Prop) (z : Spin n) := d (root A z) z

theorem cluster_eq (hx : A x) (hz : d x z ≤ 1) :
    cluster A z = {y | reach A y x} := by
  ext y
  constructor
  · rintro ⟨u,hu,h⟩
    apply extend hu hx
    have ht := triangle u z x
    rw [d_sym z x] at ht
    omega
  exact fun h => ⟨x,h,hz⟩

theorem root_eq (hx : A x) (hz : d x z ≤ 1) : root A z = root A x := by
  unfold root
  rw [cluster_eq hx hz,cluster_eq hx (by simp [d_self] : d x x ≤ 1)]

theorem same_root (hx : A x) (hy : A y) (hs : d x y ≤ 2) : root A x = root A y := by
  unfold root
  rw [cluster_eq hx (by simp [d_self] : d x x ≤ 1),cluster_eq hy (by simp [d_self] : d y y ≤ 1)]
  congr 1
  ext z
  exact ⟨fun h => extend h hy hs,fun h => extend h hx (by rwa [d_sym])⟩

theorem root_reaches (hx : A x) : reach A (root A x) x := by
  have hh : cluster A x (root A x) :=
    Classical.epsilon_spec (p:=cluster A x) ⟨x,x,refl hx,by simp [d_self]⟩
  rw [cluster_eq hx (by simp [d_self] : d x x ≤ 1)] at hh
  exact hh

theorem neighborhoods (hx : A x) (hy : A y) (h : ¬reach A x y) :
    Disjoint {z | d x z ≤ 1} {z | d y z ≤ 1} := by
  rw [Set.disjoint_left]
  intro z hxz hyz
  change d x z ≤ 1 at hxz
  change d y z ≤ 1 at hyz
  apply h (extend (refl hx) hy _)
  have ht := triangle x z y
  rw [d_sym z y] at ht
  omega

theorem shell_bound {R : ℕ} (h : narrow A R) (hx : A x) (hz : d x z ≤ 1) :
    shell A z ≤ R := by
  unfold shell
  rw [root_eq hx hz]
  have hh := h _ _ (root_reaches hx)
  have ht := triangle (root A x) x z
  omega
end Paper3.Cut
