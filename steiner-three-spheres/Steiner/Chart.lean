module
public import Steiner.ResidueRep

@[expose] public section

open scoped RealInnerProductSpace

namespace Steiner.Density
open Filter Topology
noncomputable section

abbrev Three (K : Type*) := Fin 3 → K
abbrev VRep (x : V) (v : Three R) := ∀ j : Fin 3, Rep (x j) (v j)

def nr : I → Three R := ![![48,64,192],![48,145,17],![161,64,17],![161,145,192]]
def vr : I → Three R := ![![74,160,123],![74,49,86],![135,160,86],![135,49,123]]
def ar (i : I) (s : Bool) : R := if s then ![206,142,67,3] i else ![142,206,3,67] i
def br (i : I) (s : Bool) : R := if s then ![205,159,50,4] i else ![50,4,205,159] i
def ir (i : I) (s : Bool) : R := if s then ![201,9,9,201] i else ![9,201,201,9] i

def sign (K : Type*) [One K] [Neg K] (s : Bool) : K := if s then 1 else -1

def D {K : Type*} [CommRing K] (u v : K) := 1+u^2+v^2

def chart (u v : ℝ) (s : Bool) : V :=
  vec (2*u / D u v) (2*v / D u v) (sign ℝ s*(1-u^2-v^2) / D u v)

lemma Dpos (u v : ℝ) : 0 < D u v := by unfold D; positivity

lemma chartUnit (u v : ℝ) (s : Bool) : ‖chart u v s‖ = 1 := by
  apply unit_of_dot
  unfold chart
  rw [dot]
  have hp := Dpos u v
  field_simp
  cases s <;> simp [sign,D] <;> ring

lemma recover {x y z : ℝ} {s : Bool} (hs : 0 ≤ sign ℝ s*z)
    (hx : x^2+y^2+z^2 = 1) :
    chart (x/(1+sign ℝ s*z)) (y/(1+sign ℝ s*z)) s = vec x y z := by
  have hp : 0 < 1+sign ℝ s*z := by linarith
  unfold chart
  have eq : D (x/(1+sign ℝ s*z)) (y/(1+sign ℝ s*z)) = 2/(1+sign ℝ s*z) := by
    unfold D
    field_simp
    cases s <;> simp [sign] <;> linear_combination hx
  rw [eq]
  congr 1
  · field_simp
  · field_simp
  field_simp
  cases s <;> simp [sign] <;> first | linear_combination hx | linear_combination -hx

lemma vec_eq (x : V) : vec (x 0) (x 1) (x 2) = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

lemma chooseChart (x : V) (hx : ‖x‖ = 1) : ∃ (a b : ℝ) (s : Bool), chart a b s = x := by
  have hd : (x 0)^2 + (x 1)^2 + (x 2)^2 = 1 := by
    have h := dot (x 0) (x 1) (x 2) (x 0) (x 1) (x 2)
    rw [vec_eq x,real_inner_self_eq_norm_sq,hx] at h
    nlinarith
  obtain ⟨s,h⟩ : ∃ s : Bool, 0 ≤ sign ℝ s * x 2 := by
    rcases le_total 0 (x 2) with hp|hp
    · exact ⟨true,by simpa [sign] using hp⟩
    exact ⟨false,by simpa [sign] using hp⟩
  exact ⟨_,_,s,(recover h hd).trans (vec_eq x)⟩

lemma chartData : ∀ (i : I) (s : Bool),
    D (ar i s) (br i s)*ir i s = 1 ∧
    2*ar i s*ir i s = nr i 0 ∧ 2*br i s*ir i s = nr i 1 ∧
    sign R s * (1-(ar i s)^2-(br i s)^2)*ir i s = nr i 2 := by decide

lemma chartRep (i : I) (s : Bool) {u v : ℝ}
    (hu : Rep u (ar i s)) (hv : Rep v (br i s)) : VRep (chart u v s) (nr i) := by
  have hs : Rep (sign ℝ s) (sign R s) := by
    cases s
    · exact Rep.one.neg
    exact Rep.one
  obtain ⟨hd,hx,hy,hz⟩ := chartData i s
  have hD : Rep (D u v) (D (ar i s) (br i s)) := (Rep.one.add hu.sq).add hv.sq
  intro j
  fin_cases j
  · change Rep (2*u / D u v) (nr i 0)
    rw [← hx]
    exact (Rep.two.mul hu).div hD hd
  · change Rep (2*v / D u v) (nr i 1)
    rw [← hy]
    exact (Rep.two.mul hv).div hD hd
  change Rep (sign ℝ s*(1-u^2-v^2) / D u v) (nr i 2)
  rw [← hz]
  exact (hs.mul ((Rep.one.sub hu.sq).sub hv.sq)).div hD hd

lemma vecLim {u v w : ℕ → ℝ} {x y z : ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (hw : Tendsto w atTop (𝓝 z)) :
    Tendsto (fun n => vec (u n) (v n) (w n)) atTop (𝓝 (vec x y z)) := by
  have h : Tendsto (fun n => ![u n,v n,w n]) atTop (𝓝 ![x,y,z]) := by
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact hu
    · exact hv
    exact hw
  exact (PiLp.continuous_toLp _ _).continuousAt.tendsto.comp h

lemma approxUnit (i : I) (x : V) (hx : ‖x‖ = 1) :
    ∃ n : ℕ → V, (∀ m, ‖n m‖ = 1) ∧ (∀ m, VRep (n m) (nr i)) ∧
      Tendsto n atTop (𝓝 x) := by
  obtain ⟨a,b,s,rfl⟩ := chooseChart x hx
  let u := approx a (ar i s)
  let v := approx b (br i s)
  refine ⟨fun m => chart (u m) (v m) s,fun m => chartUnit _ _ _,
    fun m => chartRep _ _ (approx_rep _ _ _) (approx_rep _ _ _),?_⟩
  have hu : Tendsto u atTop (𝓝 a) := approx_lim _ _
  have hv : Tendsto v atTop (𝓝 b) := approx_lim _ _
  have hd : Tendsto (fun m => D (u m) (v m)) atTop (𝓝 (D a b)) :=
    (tendsto_const_nhds.add (hu.pow 2)).add (hv.pow 2)
  have h := (Dpos a b).ne'
  apply vecLim
  · exact (tendsto_const_nhds.mul hu).div hd h
  · exact (tendsto_const_nhds.mul hv).div hd h
  exact (tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hu.pow 2)).sub (hv.pow 2))).div hd h

end
end Steiner.Density
