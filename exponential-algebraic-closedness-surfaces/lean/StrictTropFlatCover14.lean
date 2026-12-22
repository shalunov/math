module
public import StrictFullTrace14
@[expose] public section
noncomputable section
open Set MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {W : Set (Point (n+1))}

def omitRow (i : Fin (n+1)) (m : Fin n →₀ ℕ) : Row (n+1) :=
  i.insertNth 0 (fun j => (m j : ℤ))

theorem omitRow_inj (i : Fin (n+1)) : Function.Injective (omitRow i) := by
  intro a b he
  ext j
  have H := congrFun he (i.succAbove j)
  simpa [omitRow] using H

theorem chi_omitRow (i : Fin (n+1)) (m : Fin n →₀ ℕ) (z : Vec (n+1)) :
    chi (omitRow i m) z = ∏ j, z (i.succAbove j) ^ m j := by
  rw [chi,Fin.prod_univ_succAbove _ i]
  simp [omitRow]

theorem wt_sub (a b : Row n) (z : Fin n → ℝ) : wt (a-b) z = wt a z - wt b z := by
  simp [wt,sub_mul,Finset.sum_sub_distrib]

/-- Dropping any single coordinate of a torus of codimension at least two
leaves a polynomial relation. Its finite exponent differences include a
nonzero integer normal at every actual tropical weight, with zero in the
dropped coordinate. -/
theorem omitted_normals (hd : ¬ AtLeast W Prod.snd n) (i : Fin (n+1)) :
    ∃ S : Finset (Row (n+1)), ∀ z ∈ Trop W, ∃ a ∈ S, a ≠ 0 ∧ a i = 0 ∧ wt a z = 0 := by
  classical
  have nd : ¬ Dominant W (fun p j => p.2 (i.succAbove j)) :=
    fun h => hd ⟨i.succAboveEmb,h⟩
  unfold Dominant at nd
  push Not at nd
  obtain ⟨f,hf,zero,y,hy⟩ := nd
  obtain ⟨P,hP⟩ := as_polynomial hf
  have hn : P ≠ 0 := fun eq => hy (by rw [hP,eq,map_zero])
  let J := ↥P.support
  have : Nonempty J := (MvPolynomial.support_nonempty.mpr hn).to_subtype
  let a (m : J) := omitRow i m.val
  have hin : Function.Injective a := (omitRow_inj i).comp Subtype.val_injective
  let S := (Finset.univ : Finset (J × J)).image (fun p => a p.1 - a p.2)
  have rel (p : Point (n+1)) (hp : p ∈ W) : ∑ m : J, P.coeff m.val * chi (a m) p.2 = 0 := by
    simp only [a,chi_omitRow]
    rw [Finset.sum_coe_sort P.support (fun m => P.coeff m * ∏ j, p.2 (i.succAbove j) ^ m j)]
    have hh := zero p hp
    rw [hP,MvPolynomial.eval_eq'] at hh
    exact hh
  refine ⟨S,fun z hz => ?_⟩
  obtain ⟨b,c,hne,he⟩ := tropical_tie hz a hin (fun m : J => P.coeff m.val)
    (fun m => mem_support_iff.mp m.2) rel
  refine ⟨a b - a c,Finset.mem_image.mpr ⟨(b,c),Finset.mem_univ _,rfl⟩,
    sub_ne_zero.mpr (hin.ne hne),?_,?_⟩
  · simp [a,omitRow]
  · rw [wt_sub,he,sub_self]

theorem triangular_indep {n : ℕ} {a b : Row n} {i : Fin n} (ha : a i ≠ 0) (hz : b i = 0)
    (hb : b ≠ 0) : Indep (![a,b] : Rows 2 n) := by
  classical
  intro y
  obtain ⟨x,hx⟩ := singleton_indep hb (fun _ => y 1)
  have H : lin b x = y 1 := congrFun hx 0
  have nz : (a i : ℂ) ≠ 0 := by exact_mod_cast ha
  let u := (y 0-lin a x)/(a i : ℂ)
  let z : Vec n := Pi.single i u
  have adjust (c : Row n) : lin c (x+z) = lin c x + (c i : ℂ)*u := by
    simp only [lin,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [z]
    · intro j _ hj; simp [z,Pi.single_eq_of_ne hj]
    · simp
  refine ⟨x+z,funext fun j => ?_⟩
  fin_cases j
  · change lin a (x+z) = y 0
    rw [adjust]; dsimp [u]; field_simp; ring
  · change lin b (x+z) = y 1
    rw [adjust,hz,H]; simp

/-- A fixed finite list of full-rank *integral* codimension-two linear
spaces contains the whole actual tropicalization. The bank is chosen
before the tropical weight. No finite-fan, tropical-basis, or tropical
fundamental-theorem hypothesis is used. -/
theorem tropical_flat_cover (hd : ¬ AtLeast W Prod.snd n) :
    ∃ S : Finset (Rows 2 (n+1)), (∀ A ∈ S, Indep A) ∧
      ∀ z ∈ Trop W, ∃ A ∈ S, ∀ j, wt (A j) z = 0 := by
  classical
  choose T hT using omitted_normals hd
  let B := Finset.univ.biUnion T
  let M := ((B.product B).image (fun p => (![p.1,p.2] : Rows 2 (n+1)))).filter Indep
  refine ⟨M,fun A hA => (Finset.mem_filter.mp hA).2,fun z hz => ?_⟩
  obtain ⟨a,ha,hn,_,hza⟩ := hT 0 z hz
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ 0 := by by_contra! h; exact hn (funext h)
  obtain ⟨b,hb,hbn,hbi,hzb⟩ := hT i z hz
  refine ⟨![a,b],Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b),?_,rfl⟩,triangular_indep hi hbi hbn⟩,?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,ha⟩,
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hb⟩⟩
  · intro j; fin_cases j <;> assumption

end EAC.ResultI.StrictCone
end
