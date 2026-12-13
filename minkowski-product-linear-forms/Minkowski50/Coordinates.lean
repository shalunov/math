module

public import Minkowski50.OrbitLocal

@[expose] public section

open Filter Topology Finset Matrix
namespace Inhomogeneous
noncomputable section
variable {n : ℕ}

/-- Integer vectors and matrices are kept as real functions to avoid coercion-sensitive statements. -/
def ZVec (x : Vec n) : Prop := ∀ i, ∃ z : ℤ, x i = z
def ZMat (A : Mat n) : Prop := ∀ i j, ∃ z : ℤ, A i j = z

def ProdErr (A : Mat n) (c x : Vec n) : ℝ := ∏ i, |(c - A *ᵥ x) i|
def Far (A : Mat n) (c : Vec n) : Prop :=
  ∀ x, ZVec x → (1:ℝ)/2^n ≤ ProdErr A c x
def Cubic (A : Mat n) : Prop :=
  ∃ U : Mat n, ZMat U ∧ |U.det| = 1 ∧ (A*U)ᵀ * (A*U) = 1

lemma ZVec.add {x y : Vec n} (hx : ZVec x) (hy : ZVec y) : ZVec (x+y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a+b,by simp [ha,hb]⟩

lemma ZMat.act {U : Mat n} (hu : ZMat U) {x : Vec n} (hx : ZVec x) : ZVec (U *ᵥ x) := by
  intro i
  choose z hz using hu i
  choose w hw using hx
  refine ⟨∑ j, z j*w j, ?_⟩
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, hz, hw]

lemma hit_iff (A : Mat n) (c : Vec n) :
    Hit A c ↔ ∃ v, ZVec v ∧ ProdErr A c v ≤ |A.det| / 2^n := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun i => (x i : ℝ), fun i => ⟨x i,rfl⟩,?_⟩
    simpa only [ProdErr, Matrix.mulVec, dotProduct, Pi.sub_apply, abs_sub_comm] using hx
  · rintro ⟨v,hv,h⟩
    choose x hx using hv
    exact ⟨x,by simpa only [ProdErr, Matrix.mulVec, dotProduct, Pi.sub_apply, hx,
      abs_sub_comm] using h⟩

lemma hit_change (A U : Mat n) (c b : Vec n) (hu : ZMat U) (hdu : |U.det| = 1)
    (hb : ZVec b) (h : Hit (A*U) (c - A *ᵥ b)) : Hit A c := by
  obtain ⟨v,hv,hv'⟩ := (hit_iff _ _).mp h
  refine (hit_iff _ _).mpr ⟨b+U *ᵥ v, hb.add (hu.act hv),?_⟩
  rw [det_mul, abs_mul, hdu, mul_one] at hv'
  simpa only [ProdErr, mulVec_add, mulVec_mulVec, ← sub_sub] using hv'

lemma hit_move (A U : Mat n) (c : Vec n) (hu : ZMat U) (hdu : |U.det| = 1)
    (h : Hit (A*U) c) : Hit A c := by
  apply hit_change A U c 0 hu hdu (fun i => ⟨0,by simp⟩)
  simpa using h

lemma hit_translate (A : Mat n) (c b : Vec n) (hb : ZVec b)
    (h : Hit A (c - A *ᵥ b)) : Hit A c := by
  apply hit_change A 1 c b (by
    intro i j
    by_cases hij : i=j
    · exact ⟨1,by simp [Matrix.one_apply,hij]⟩
    · exact ⟨0,by simp [Matrix.one_apply,hij]⟩) (by simp) hb
  simpa using h

lemma Far.change {A : Mat n} {c : Vec n} (hf : Far A c) {U : Mat n} (hu : ZMat U) :
    Far (A*U) c := by
  intro x hx
  simpa only [ProdErr, mulVec_mulVec] using hf _ (hu.act hx)

lemma Far.translate {A : Mat n} {c : Vec n} (hf : Far A c) {b : Vec n} (hb : ZVec b) :
    Far A (c - A *ᵥ b) := by
  intro x hx
  simpa only [ProdErr, mulVec_add, ← sub_sub] using hf _ (hb.add hx)

lemma MLim.mulConst {A : ℕ → Mat n} {B : Mat n} (h : MLim A B) (U : Mat n) :
    MLim (fun k => A k * U) (B * U) := by
  intro i j
  simpa only [Matrix.mul_apply] using
    tendsto_finsetSum univ (fun l _ => (h i l).mul_const (U l j))

lemma MLim.act {A : ℕ → Mat n} {B : Mat n} (h : MLim A B)
    {x : ℕ → Vec n} {y : Vec n} (hx : VLim x y) :
    VLim (fun k => A k *ᵥ x k) (B *ᵥ y) := by
  intro i
  simpa only [Matrix.mulVec, dotProduct] using
    tendsto_finsetSum univ (fun j _ => (h i j).mul (hx j))

lemma MLim.actConst {A : ℕ → Mat n} {B : Mat n} (h : MLim A B) (x : Vec n) :
    VLim (fun k => A k *ᵥ x) (B *ᵥ x) := h.act (x := fun _ => x) (fun _ => tendsto_const_nhds)

lemma VLim.sub {c x : ℕ → Vec n} {b y : Vec n} (h : VLim c b) (h' : VLim x y) :
    VLim (fun k => c k - x k) (b-y) := fun i => (h i).sub (h' i)

lemma far_limit {A : ℕ → Mat n} {c : ℕ → Vec n} {B : Mat n} {b : Vec n}
    (ha : MLim A B) (hc : VLim c b) (hdet : ∀ k, |(A k).det| = 1)
    (hf : ∀ k, ¬ Hit (A k) (c k)) : Far B b := by
  intro x hx
  have ht : Tendsto (fun k => ProdErr (A k) (c k) x) atTop (𝓝 (ProdErr B b x)) :=
    tendsto_finsetProd univ (fun i _ => ((hc.sub (ha.actConst x)) i).abs)
  apply ge_of_tendsto ht
  exact Eventually.of_forall (fun k => le_of_not_gt (fun h =>
    hf k ((hit_iff _ _).mpr ⟨x,hx,by rw [hdet k]; exact h.le⟩)))

end
end Inhomogeneous
