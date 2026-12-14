module
public import Steiner.Chart

@[expose] public section

open scoped RealInnerProductSpace
namespace Steiner.Density
noncomputable section

section
variable {K : Type*} [CommRing K]
def mul3 (a b : Three K) := a 0*b 0 + a 1*b 1 + a 2*b 2

def cross (a b : Three K) : Three K :=
  ![a 1*b 2-a 2*b 1, a 2*b 0-a 0*b 2, a 0*b 1-a 1*b 0]

def det (a b c : Three K) := mul3 a (cross b c)
def top (a b c : Three K) := cross b c + cross c a + cross a b

lemma dots (a b c : Three K) :
    mul3 a (top a b c) = det a b c ∧ mul3 b (top a b c) = det a b c ∧
    mul3 c (top a b c) = det a b c := by
  simp [mul3,det,top,cross]; constructor
  · ring
  constructor <;> ring

lemma dual (a b c x : Three K) (i : Fin 3) :
    det a b c * x i = mul3 a x * cross b c i + mul3 b x * cross c a i +
      mul3 c x * cross a b i := by
  fin_cases i <;> simp [det,mul3,cross] <;> ring

set_option maxHeartbeats 600000 in
lemma mul_det (a b c x y z : Three K) :
    det a b c * det x y z =
      det ![mul3 a x,mul3 a y,mul3 a z]
          ![mul3 b x,mul3 b y,mul3 b z]
          ![mul3 c x,mul3 c y,mul3 c z] := by
  simp [det,mul3,cross]
  ring

end

lemma ip (a b : V) : ⟪a,b⟫ = mul3 a.ofLp b.ofLp := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,mul3]
  ring

lemma vi (x : Three ℝ) (y : ℝ) :
    (vec (x 0/y) (x 1/y) (x 2/y)).ofLp = fun i => x i / y := by
  funext i; fin_cases i <;> rfl

def solve (a b c : V) : V :=
  let t := top a.ofLp b.ofLp c.ofLp
  let d := det a.ofLp b.ofLp c.ofLp
  vec (t 0/d) (t 1/d) (t 2/d)

lemma solve_spec {a b c : V} (h : det a.ofLp b.ofLp c.ofLp ≠ 0) :
    ⟪a,solve a b c⟫ = 1 ∧ ⟪b,solve a b c⟫ = 1 ∧ ⟪c,solve a b c⟫ = 1 := by
  have help (u : V) (hh : mul3 u.ofLp (top a.ofLp b.ofLp c.ofLp) = det a.ofLp b.ofLp c.ofLp) :
      ⟪u,solve a b c⟫ = 1 := by
    rw [ip]
    unfold solve
    rw [vi]
    rw [← div_self h,← hh]
    unfold mul3
    ring
  obtain ⟨x,y,z⟩ := dots a.ofLp b.ofLp c.ofLp
  exact ⟨help _ x,help _ y,help _ z⟩

lemma eq_of_dots {a b c x y : V} (h : det a.ofLp b.ofLp c.ofLp ≠ 0)
    (e : ⟪a,x⟫ = ⟪a,y⟫) (f : ⟪b,x⟫ = ⟪b,y⟫) (g : ⟪c,x⟫ = ⟪c,y⟫) :
    x = y := by
  simp only [ip] at e f g
  apply PiLp.ext
  intro i
  apply mul_left_cancel₀ h
  rw [dual,dual,e,f,g]

def j1 : I → I := ![1,0,0,0]
def j2 : I → I := ![2,2,1,1]
def j3 : I → I := ![3,3,3,2]

lemma indices : ∀ i : I, j1 i ≠ i ∧ j2 i ≠ i ∧ j3 i ≠ i ∧
    j1 i ≠ j2 i ∧ j1 i ≠ j3 i ∧ j2 i ≠ j3 i := by decide

lemma except : ∀ i j : I, j ≠ i → j = j1 i ∨ j = j2 i ∨ j = j3 i := by decide

def vol (n : I → V) (i : I) :=
  det (n (j1 i)).ofLp (n (j2 i)).ofLp (n (j3 i)).ofLp

def vertex (n : I → V) (i : I) := solve (n (j1 i)) (n (j2 i)) (n (j3 i))

lemma incidence {n : I → V} {i j : I} (h : vol n i ≠ 0) (hji : j ≠ i) :
    ⟪n j,vertex n i⟫ = 1 := by
  obtain ⟨x,y,z⟩ := solve_spec h
  rcases except _ _ hji with rfl|rfl|rfl
  · exact x
  · exact y
  exact z

lemma nonsingular (T : Frame) (i : I) : vol T.n i ≠ 0 := by
  obtain ⟨ha,hb,hc,hab,hac,hbc⟩ := indices i
  let u := fun j => T.v i - T.v j
  have diagonal {j : I} (h : j ≠ i) : 0 < mul3 (T.n j).ofLp (u j).ofLp := by
    rw [← ip,show u j = T.v i - T.v j from rfl,inner_sub_right,T.incident h]
    exact sub_pos.mpr (T.inside _)
  have off {j k : I} (h : j ≠ i) (e : j ≠ k) :
      mul3 (T.n j).ofLp (u k).ofLp = 0 := by
    rw [← ip,show u k = T.v i - T.v k from rfl,inner_sub_right,T.incident h,T.incident e,sub_self]
  suffices 0 < vol T.n i * det (u (j1 i)).ofLp (u (j2 i)).ofLp (u (j3 i)).ofLp from
    left_ne_zero_of_mul this.ne'
  unfold vol
  rw [mul_det,off ha hab,off ha hac,off hb hab.symm,off hb hbc,off hc hac.symm,off hc hbc.symm]
  have eq (x y z : ℝ) : det ![x,0,0] ![0,y,0] ![0,0,z] = x*(y*z) := by simp [det,mul3,cross]
  rw [eq]
  exact mul_pos (diagonal ha) (mul_pos (diagonal hb) (diagonal hc))

lemma recover_vertex (T : Frame) (i : I) : vertex T.n i = T.v i := by
  obtain ⟨ha,hb,hc,_⟩ := indices i
  have h := nonsingular T i
  apply eq_of_dots h
  · rw [incidence h ha,T.incident ha]
  · rw [incidence h hb,T.incident hb]
  rw [incidence h hc,T.incident hc]

end
end Steiner.Density
