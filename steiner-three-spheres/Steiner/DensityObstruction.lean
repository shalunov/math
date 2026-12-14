module
public import Steiner.DensityPoly
public import Steiner.ApproxFrame
public import Steiner.TestMask

@[expose] public section

namespace Steiner.Density
open Elim
noncomputable section

def permittedOrder (i j k : I) : Prop :=
  -144*(mul3 (vr i) (vr j)+1) = -1158 ∧
  -144*(mul3 (vr i) (vr k)+1) = 1208 ∧
  -144*(mul3 (vr j) (vr k)+1) = 3912

lemma data : permittedOrder 0 1 2 ∧ permittedOrder 1 0 3 ∧
    permittedOrder 2 3 0 ∧ permittedOrder 3 2 1 ∧
    ∀ i, 72*(mul3 (vr i) (vr i)-1) = 2125 := by unfold permittedOrder; decide

def diagonal (T : Frame) (i : I) := 72*(T.A i ^ 2-1)
def coeff (T : Frame) (i j : I) := -144*(T.c i j+1)

variable {T : Frame}

lemma diagRep (hv : ∀ i, VRep (T.v i) (vr i)) (i : I) : Rep (diagonal T i) 2125 := by
  unfold diagonal
  rw [← T.c_diag, ← data.2.2.2.2 i]
  unfold Frame.c
  rw [ip]
  have h72 : Rep 72 72 := by simpa using Rep.integer 72
  exact h72.mul ((mulRep (hv i) (hv i)).sub Rep.one)

lemma coeffRep (hv : ∀ i, VRep (T.v i) (vr i)) (i j : I) :
    Rep (coeff T i j) (-144*(mul3 (vr i) (vr j)+1)) := by
  have h144 : Rep (-144) (-144) := by simpa using Rep.integer (-144)
  unfold coeff Frame.c
  rw [ip]
  exact h144.mul ((mulRep (hv i) (hv j)).add Rep.one)

lemma equation {i j : I} {x y : ℝ}
    (e : Q (T.A i) (T.A j) (T.c i j) x y = 0) :
    E (diagonal T i) (diagonal T j) (coeff T i j) 288 x y = 0 := by
  unfold E diagonal coeff
  unfold Q at e
  linear_combination 72*e

lemma flip {i j : I} {x y : ℝ} (e : Q (T.A i) (T.A j) (T.c i j) x y = 0) :
    Q (T.A j) (T.A i) (T.c j i) y x = 0 := by rw [Q_swap,T.c_sym]; exact e

lemma blocks (hv : ∀ i, VRep (T.v i) (vr i)) {i j k : I} {x y z : ℝ}
    (hp : permittedOrder i j k)
    (e : Q (T.A i) (T.A j) (T.c i j) x y = 0)
    (f : Q (T.A i) (T.A k) (T.c i k) x z = 0)
    (g : Q (T.A j) (T.A k) (T.c j k) y z = 0) :
    ((1-x:ℝ):ℂ) ∉ solvableByRad ℚ ℂ := by
  let a : Fin 6 → ℝ := ![diagonal T i,diagonal T j,diagonal T k,coeff T i j,coeff T i k,coeff T j k]
  have ha : ∀ t, Rep (a t) (resid t) := by
    intro t
    fin_cases t
    · exact diagRep hv i
    · exact diagRep hv j
    · exact diagRep hv k
    · change Rep (coeff T i j) (-1158)
      rw [← hp.1]
      exact coeffRep hv i j
    · change Rep (coeff T i k) 1208
      rw [← hp.2.1]
      exact coeffRep hv i k
    change Rep (coeff T j k) 3912
    rw [← hp.2.2]
    exact coeffRep hv j k
  have hn := nonradical ha (x:=x) (y:=y) (z:=z) (equation e) (equation f) (equation g)
  intro hr
  push_cast at hr
  exact hn (by simpa using sub_mem (one_mem _) hr)

lemma select (hv : ∀ i, VRep (T.v i) (vr i)) {i j k : I} {x y z : ℝ}
    (s : Sorted (i,j,k)) (ht : T.distinct i j k (x,y,z)) :
    ((1-x:ℝ):ℂ) ∉ solvableByRad ℚ ℂ ∨ ((1-y:ℝ):ℂ) ∉ solvableByRad ℚ ℂ ∨
    ((1-z:ℝ):ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨_,_,_,a,b,c⟩ := ht
  rcases Disphenoid.options i j k s.1 s.2 with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact Or.inl (blocks hv data.1 a b c)
  · exact Or.inr (Or.inl (blocks hv data.2.1 (flip a) c b))
  · exact Or.inr (Or.inl (blocks hv data.2.2.1 c (flip a) (flip b)))
  exact Or.inr (Or.inr (blocks hv data.2.2.2.1 (flip c) (flip b) (flip a)))

theorem obstruction (hv : ∀ i, VRep (T.v i) (vr i)) (h : Separated T) (S : T.Inclusive) :
    ∃ b ∈ S.val, (b.radius:ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨p,rfl⟩ := T.full_surjective S
  rcases p with p|e
  · have hs : Sorted p.val :=
      (p.property.resolve_right (fun y => (h y.1.2).not_ge y.2.le)).1
    suffices hh : ∀ u : XYZ, T.valid p.val u →
        ∃ b ∈ T.place p.val u, (b.radius:ℂ) ∉ solvableByRad ℚ ℂ from hh _ (T.choice_spec p)
    rintro ⟨x,y,z⟩ hu
    rcases select hv hs hu.2 with e|e|e
    · exact ⟨T.corner p.val.1 x,by simp [Frame.place],e⟩
    · exact ⟨T.corner p.val.2.1 y,by simp [Frame.place],e⟩
    exact ⟨T.corner p.val.2.2 z,by simp [Frame.place],e⟩
  exact ((h (show e.val.1 < e.val.2 from e.property.1).ne).ne' e.property.2).elim

def RationalVertices (U : Frame) := ∀ i j, ∃ a : ℚ, (a:ℝ) = U.v i j

/-- In inradius-one frames, arbitrarily close approximations with rational
vertices and four strict solutions, none by radicals. This is density up to
similarity; no rotation or change of axes is required after normalization. -/
theorem dense (T : Frame) (h : T.disjointTests) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Frame, (∀ i, ‖U.v i - T.v i‖ < ε) ∧ RationalVertices U ∧ U.disjointTests ∧
      Nat.card U.Strict = 4 ∧ Nat.card U.Inclusive = 4 ∧
      ∀ S : U.Inclusive, ∃ b ∈ S.val, (b.radius:ℂ) ∉ solvableByRad ℚ ℂ := by
  obtain ⟨U,he,hs,hn,hv⟩ := perturb T (fun {_ _} h' => (T.apart_iff _ _).mp (h h')) hε
  have hu : ∀ i, VRep (U.v i) (vr i) := by
    intro i
    rw [hv i]
    exact vertexRep hn i
  have hc : U.disjointTests := fun {_ _} h' => (U.apart_iff _ _).mpr (hs h')
  obtain ⟨_,a,b⟩ := U.disjoint_counts hc
  exact ⟨U,he,fun i j => (hu i j).rational,hc,a,b,obstruction hu hs⟩

end
end Steiner.Density
