import IU11121Model

/-! §13.B.1. For each name, one internal ground relation on
(d × carrier) × k works simultaneously for every actual generic.
The first coordinate of each row is a ground index and condition.
The checked object tested for membership is the entire ordered pair. -/
namespace IU13B1.MeasureRows
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension

variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
variable (A : Presentation P) {G : Set M.obj} (g : Generic P G)

def Positive (M : ZFCModel.{0}) (C E τ r x : M.obj) :=
  ∃ i p b u, r = M.ordered i p ∧ b = M.ordered i x ∧ Checked M C b u ∧ Belongs M E p u τ

theorem dPositive (M : ZFCModel.{0}) (C E τ r x : ℕ) :
    M.D (fun s => Positive M (s C) (s E) (s τ) (s r) (s x)) := by
  unfold Positive
  apply D.some
  apply D.some
  apply D.some
  apply D.some
  exact (D.orderedEq M (r+4) 3 2).both ((D.orderedEq M 1 3 (x+4)).both
    ((dChecked M (C+4) 1 0).both (dBelongs M (E+4) 2 0 (τ+4))))

theorem checked_test (τ b u : M.obj) (hu : Checked M A.carrier b u) :
    g.mem (check A g b) (g.name τ) ↔ ∃ p ∈ G, Belongs M A.edges p u τ := by
  rw [check_eq A g hu]
  exact satisfaction A g (.mem 0 1) (push u (M.env τ))

theorem pair_test (τ i x : M.obj) :
    (extension A g).atPair (g.name τ) (check A g i) (check A g x) ↔
      ∃ p ∈ G, Positive M A.carrier A.edges τ (M.ordered i p) x := by
  change g.mem ((target A g).ordered (check A g i) (check A g x)) (g.name τ) ↔ _
  rw [← old_ordered]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := labels_total M A.carrier (M.ordered i x)
    obtain ⟨p,hp,e⟩ := (checked_test A g τ _ _ hu).mp h
    exact ⟨p,hp,i,p,_,u,rfl,rfl,hu,e⟩
  · rintro ⟨p,hp,j,q,b,u,eq,rfl,hu,e⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact (checked_test A g τ _ _ hu).mpr ⟨_,hp,e⟩

theorem named_rows (τ d k : M.obj) :
    ∃ I, M.Product d A.carrier I ∧ ∃ D,
      M.Rel I k D (Positive M A.carrier A.edges τ) ∧
      ∀ (G : Set M.obj) (g : Generic P G) i, M.mem i d → ∀ x, M.mem x k →
        ((extension A g).atPair (g.name τ) (check A g i) (check A g x) ↔
          ∃ p ∈ G, M.atPair D (M.ordered i p) x) := by
  obtain ⟨I,hI⟩ := M.cartesian d A.carrier
  obtain ⟨D,hD⟩ := M.relate I k (push A.carrier (push A.edges (M.env τ)))
    (fun s => Positive M (s 2) (s 3) (s 4) (s 0) (s 1)) (dPositive M 5 6 7 0 1)
  change M.Rel I k D (Positive M A.carrier A.edges τ) at hD
  refine ⟨I,hI,D,hD,fun H h i hi x hx => (pair_test A h τ i x).trans ?_⟩
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  exact (hD.2 _ _ ((product_entry hI i p).mpr
    ⟨hi,(A.valid p).mpr (h.valid p hp)⟩) hx).symm

theorem rows (R : (extension A g).obj) (d k : M.obj) :
    ∃ I, M.Product d A.carrier I ∧ ∃ D, ∀ i, M.mem i d → ∀ x, M.mem x k →
      ((extension A g).atPair R (check A g i) (check A g x) ↔
        ∃ p ∈ G, M.atPair D (M.ordered i p) x) := by
  obtain ⟨τ,rfl⟩ := as_name g R
  obtain ⟨I,hI,D,_,h⟩ := named_rows A τ d k
  exact ⟨I,hI,D,h G g⟩

end IU13B1.MeasureRows
