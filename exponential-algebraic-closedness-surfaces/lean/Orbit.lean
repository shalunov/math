module
public import Complement
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI
variable {n k : ℕ} {V : Set (Point n)} {A : Rows k n}

theorem torus_product {f g : Vec n → ℂ} (hf : Poly f) (hg : Poly g)
    (h : ∀ y, Torus y → f y * g y = 0) : (∀ y, f y = 0) ∨ (∀ y, g y = 0) := by
  obtain ⟨P,hP⟩ := as_polynomial hf
  obtain ⟨Q,hQ⟩ := as_polynomial hg
  let T : MvPolynomial (Fin n) ℂ := ∏ i, X i
  have ht : T ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero _
  have H : P * Q * T = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_mul,map_zero,map_mul,← hP,← hQ]
    by_cases hy : Torus y
    · rw [h y hy,zero_mul]
    · unfold Torus at hy
      push Not at hy
      obtain ⟨i,hi⟩ := hy
      simp only [T,map_prod,eval_X]
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,mul_zero]
  rcases mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right ht) with he | he
  · left; simp [hP,he]
  · right; simp [hQ,he]

def moved (p : Point n) (T : Rows n n) (t : Vec n) : Point n :=
  (p.1,p.2 * monMap T t)

theorem move_clear (p : Point n) (T : Rows n n) {f : (Coord n → ℂ) → ℂ} (hf : Poly f) :
    ∃ g d : Vec n → ℂ, Poly g ∧ ∀ t, Torus t →
      d t ≠ 0 ∧ f (coords (moved p T t)) * d t = g t := by
  let H := fun (v : Coord n → ℂ) => Sum.elim p.1 (fun j => p.2 j * v (.inr j))
  have hh : ∀ i, Poly (fun v => H v i) := by
    rintro (i|i)
    · exact Poly.c _
    · exact (Poly.c _).mul (Poly.x _)
  obtain ⟨g,d,hg,_,he⟩ := clear_pair T (hf.comp H hh)
  let u := fun t : Vec n => coords (0,t)
  refine ⟨g ∘ u,d ∘ u,hg.comp u ?_,fun t ht => ?_⟩
  · rintro (i|i)
    · exact Poly.c 0
    · exact Poly.x i
  · have hh' : H (coords (pairMap T (0,t))) = coords (moved p T t) := by
      funext j; cases j <;> rfl
    have H' := he (0,t) ht
    rw [hh'] at H'
    exact H'

theorem moved_mem (p : Point n) (hp : p ∈ V) (hc : ClosedG V)
    {T : Rows n n} (h : A*T = 0) {t : Vec n} (ht : Torus t) :
    moved p T t ∈ enlarged V A := by
  have he : monMap A (p.2 * monMap T t) = monMap A p.2 := by
    have hh := (mon_comp A T ht).symm
    rw [h] at hh
    funext i
    change (∏ j, (p.2 j * monMap T t j) ^ A i j) = _
    simp only [mul_zpow,Finset.prod_mul_distrib]
    change monMap A p.2 i * monMap A (monMap T t) i = _
    rw [hh]
    simp [monMap,chi]
  refine ⟨fun i => mul_ne_zero (hc.1 p hp i) (mon_torus T ht i),p,hp,?_⟩
  unfold joint moved
  simp only [he]

theorem moved_covers {B : Rows n k} (hc : ClosedG V) {p : Point n} (hp : p ∈ enlarged V A) :
    ∃ v ∈ V, ∃ t, Torus t ∧ moved v (1-B*A) t = p := by
  obtain ⟨ht,v,hv,he⟩ := hp
  have hx : v.1 = p.1 := funext fun i => congrFun he (.inl i)
  have hy : monMap A v.2 = monMap A p.2 := funext fun i => congrFun he (.inr i)
  let t := p.2 / v.2
  have htv : Torus t := fun i => div_ne_zero (ht i) (hc.1 v hv i)
  have eq : monMap A t = 1 := by
    funext i
    change (∏ j, (p.2 j / v.2 j) ^ A i j) = 1
    simp only [div_zpow,Finset.prod_div_distrib]
    change monMap A p.2 i / monMap A v.2 i = 1
    rw [← hy,div_self (mon_torus A (hc.1 v hv) i)]
  have e : monMap (1-B*A) t = t := by
    have ee := mon_plus (1-B*A) (B*A) htv
    rw [sub_add_cancel,mon_one,mon_comp B A htv,eq] at ee
    have hh : monMap B 1 = 1 := by ext; simp [monMap,chi]
    rw [hh,mul_one] at ee
    exact ee.symm
  refine ⟨v,hv,t,htv,Prod.ext hx ?_⟩
  change v.2 * monMap (1-B*A) t = p.2
  rw [e]
  exact funext fun i => mul_div_cancel₀ _ (hc.1 v hv i)

theorem enlarged_irred (hs : Sat A) (hc : ClosedG V) (hi : Irred V) :
    Irred (enlarged V A) := by
  obtain ⟨B,hB⟩ := hs
  let T := 1-B*A
  have hT : A*T = 0 := by simp [T,Matrix.mul_sub,← Matrix.mul_assoc,hB]
  refine ⟨hi.1.mono (included hc A),?_⟩
  intro f g hf hg hz
  have sep (p : Point n) (hp : p ∈ V) :
      (∀ t, Torus t → f (coords (moved p T t)) = 0) ∨
      (∀ t, Torus t → g (coords (moved p T t)) = 0) := by
    obtain ⟨u,d,hu,he⟩ := move_clear p T hf
    obtain ⟨w,c,hw,he'⟩ := move_clear p T hg
    have h := torus_product hu hw (fun t ht => by
      rw [← (he _ ht).2,← (he' _ ht).2,mul_mul_mul_comm,hz _ (moved_mem p hp hc hT ht),zero_mul])
    exact h.imp (fun h t ht => (mul_eq_zero.mp ((he _ ht).2.trans (h t))).resolve_right (he _ ht).1)
      (fun h t ht => (mul_eq_zero.mp ((he' _ ht).2.trans (h t))).resolve_right (he' _ ht).1)
  by_contra! h
  obtain ⟨⟨p,hp,hfp⟩,r,hr,hgr⟩ := h
  obtain ⟨v,hv,t,ht,rfl⟩ := moved_covers (B := B) hc hp
  obtain ⟨w,hw,u,hu,rfl⟩ := moved_covers (B := B) hc hr
  let H := fun (s : Vec n) (x : Coord n → ℂ) =>
    Sum.elim (fun i => x (.inl i)) (fun i => x (.inr i) * monMap T s i)
  have hH (s : Vec n) : ∀ j, Poly (fun x => H s x j) := by
    rintro (j|j)
    · exact Poly.x _
    · exact (Poly.x _).mul (Poly.c _)
  have e (p : Point n) (s : Vec n) : H s (coords p) = coords (moved p T s) := by
    funext j; cases j <;> rfl
  have h' := hi.2 _ _ (hf.comp (H t) (hH t)) (hg.comp (H u) (hH u)) (fun p hp => by
    rw [e,e]
    exact mul_eq_zero.mpr ((sep p hp).imp (fun a => a t ht) (fun b => b u hu)))
  simp_rw [e] at h'
  exact h'.elim (fun a => hfp (a v hv)) (fun b => hgr (b w hw))
end EAC.ResultI
end
