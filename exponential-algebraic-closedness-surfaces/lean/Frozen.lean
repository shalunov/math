module
public import Binomial
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.Count
variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
    {q : (Point n → ℂ) →ₐ[ℂ] K} {F : fiberRing q}
    {P : Pattern (ExpIndex n)}

def Minor (a b : Row n) := ∃ l k, a l * b k ≠ a k * b l
def Wide (P : Pattern (ExpIndex n)) :=
  ∃ i j k l, pair P i j ∧ pair P k l ∧ Minor (row i j) (row k l)

open Classical in
def tag (P : Pattern (ExpIndex n)) (x : Vec n) (i j : ExpIndex n) :=
  if pair P i j then Complex.exp (lin (row i j) x) else 0

theorem tag_eq {x y : Vec n} (h : tag P x = tag P y) {i j} (hij : pair P i j) :
    Complex.exp (lin (row i j) x) = Complex.exp (lin (row i j) y) := by
  simpa [tag,hij] using congrFun (congrFun h i) j

namespace Display
variable (D : Display (q := q) F)

def fits (P : Pattern (ExpIndex n)) (x : Vec n) :=
  ∃ e, At q x e ∧ (∀ i ∈ F.support, e (D.a i) ≠ 0) ∧ MinimalSums P (D.term e x)

def frozen (x : Vec n) (u : Finset (ExpIndex n)) : Aff q :=
  ∑ i ∈ u, Complex.exp (lin (asRow i) x) • D.a i

theorem fixed_zero {x y : Vec n} (h : tag P x = tag P y) (hfit : D.fits P y)
    {u} (hu : u ∈ P) (hu' : u.Nonempty) :
    ∃ e, At q y e ∧ e (D.frozen x u) = 0 := by
  obtain ⟨e,he,_,hm⟩ := hfit
  obtain ⟨j,hj⟩ := hu'
  refine ⟨e,he,?_⟩
  apply mul_right_cancel₀ (Complex.exp_ne_zero (lin (asRow j) y))
  rw [frozen,map_sum,Finset.sum_mul,zero_mul]
  have hz := congrArg (· * Complex.exp (lin (asRow j) x)) (hm u hu).1
  rw [Finset.sum_mul,zero_mul] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i hi
  have hs (z : Vec n) : lin (row i j) z = lin (asRow i) z - lin (asRow j) z := by
    simp [row,lin,sub_mul,Finset.sum_sub_distrib]
  have hh := tag_eq h (i := i) (j := j) ⟨u,hu,hi,hj⟩
  rw [hs,hs,Complex.exp_sub,Complex.exp_sub,
    div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)] at hh
  rw [map_smul,smul_eq_mul,term]
  linear_combination e (D.a i) * hh

theorem has_pair (hP : Groups F.support P) (hF : F ≠ 0) {x : Vec n} (h : D.fits P x) :
    ∃ i j, pair P i j ∧ i ≠ j := by
  obtain ⟨e,_,hne,hz⟩ := h
  have hneP : P.Nonempty := by
    by_contra! he
    have h := hP.2 (fun _ => (1:ℕ))
    simp [he] at h
    exact hF h
  obtain ⟨u,hu⟩ := hneP
  obtain ⟨i,hi⟩ := (hP.1 u hu).1
  by_contra hh
  have hs : u = {i} := by
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj => by_contra fun hji => hh ⟨j,i,⟨u,hu,hj,hi⟩,hji⟩,fun h => h.symm ▸ hi⟩
  have h0 := (hz u hu).1
  rw [hs,Finset.sum_singleton,term] at h0
  exact mul_ne_zero (hne i ((hP.1 u hu).2 hi)) (Complex.exp_ne_zero _) h0

theorem restricted {x : Vec n} (hP : Groups F.support P)
    (hf : ∀ u ∈ P, D.frozen x u = 0)
    {E : Type} [Field E] [Algebra ℂ E] (c : functionField q →ₐ[ℂ] E)
    (v : Fin n → E) (hv : ∀ i j, pair P i j → mon v i = mon v j) :
    aevalTower c (fun k => algebraMap ℂ E (expo x k) * v k) F = 0 := by
  let f := c.comp (incAff q)
  have hd : f D.d ≠ 0 := by
    intro h
    have hh := c.injective (h.trans (map_zero c).symm)
    exact D.nz (Subtype.ext (congrArg (fun z : functionField q => z.val) hh))
  let y := fun k => algebraMap ℂ E (expo x k) * v k
  change eval₂ c.toRingHom y F = 0
  rw [eval₂_eq,hP.2]
  apply Finset.sum_eq_zero
  intro u hu
  obtain ⟨j,hj⟩ := (hP.1 u hu).1
  apply mul_left_cancel₀ hd
  rw [Finset.mul_sum,mul_zero]
  have hz := congrArg (fun b => f b * mon v j) (hf u hu)
  rw [frozen,map_sum,Finset.sum_mul,map_zero,zero_mul] at hz
  refine Eq.trans (Finset.sum_congr rfl ?_) hz
  intro i hi
  have H : mon y i = algebraMap ℂ E (Complex.exp (lin (asRow i) x)) * mon v j := by
    rw [← mon_exp,← hv i j ⟨u,hu,hi,hj⟩]
    unfold y
    rw [mon_mul]
    simp [mon,map_prod]
  have ha : f (D.a i) = f D.d * c (F.coeff i) := by
    unfold f
    rw [AlgHom.comp_apply,D.ratio,map_mul,AlgHom.comp_apply]
  rw [← mon_eq,H,map_smul,ha,Algebra.smul_def]
  change f D.d * (c (F.coeff i) * _) = _
  ring

theorem wide_of_frozen (hq : Generic V q) (hc : AddDim V 1) (hp : Prime F)
    (hchar : noCharacter (q := q) F) (hP : Groups F.support P)
    {x} (hx : D.fits P x) (hf : ∀ u ∈ P, D.frozen x u = 0) : Wide P := by
  obtain ⟨i,j,hij,ne⟩ := D.has_pair hP hp.ne_zero hx
  have hr : row i j ≠ 0 := sub_ne_zero.mpr (asRow_inj.ne ne)
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hr
  by_contra hn
  apply one_direction hq hc hp hchar x (i := i) (j := j) l hl
  intro E _ _ c z hz
  apply D.restricted hP hf
  intro u v huv
  exact ruling_eq (fun k => by_contra fun h => hn ⟨i,j,u,v,hij,huv,l,k,h⟩) z hz
end Display
end EAC.ResultI.Count
end
