module
public import PulledSigns14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Trace14
open EAC.ResultI.Count.HP.Uniform.Exact14 Geo
def fullSlope (s : Option Bool) := 2*halfSlope s
def fullMap (s : Fin 2 → Option Bool) (u : Space 2) : Space 2 :=
  fun j => halfOffset (s j)+fullSlope (s j)*u j
theorem full_eq (s : Fin 2 → Option Bool) (u : Space 2) : shrink s (twiceArg u) = fullMap s u := by
  funext j; simp only [shrink,twiceArg,fullMap,fullSlope]; ring
theorem full_inside {s : Fin 2 → Option Bool} {u : Space 2} (hu : cube u) : cube (fullMap s u) := by
  rw [← full_eq]; apply shrink_inside
  intro j; change 0 < 2*u j ∧ 2*u j < 2
  constructor <;> linarith [(hu j).1,(hu j).2]
theorem full_mix (s : Fin 2 → Option Bool) (x y : Space 2) (t : ℝ) :
    fullMap s (mix x y t) = mix (fullMap s x) (fullMap s y) t := by
  funext j; simp only [fullMap,mix];ring
def fullWeight (s : Fin 2 → Option Bool) (a : Index 2) : ℝ := ∏ j, fullSlope (s j)^(a j)
theorem fullWeight_bump (s : Fin 2 → Option Bool) (a : Index 2) (j : Fin 2) :
    fullWeight s (bump a j) = fullWeight s a * fullSlope (s j) := by
  calc
    _ = ∏ k, fullSlope (s k)^(a k) * (if k=j then fullSlope (s k) else 1) := by
      apply Finset.prod_congr rfl; intro k _
      by_cases he : k=j <;> simp [bump,he,pow_succ]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [fullWeight]
theorem fullWeight_small (s : Fin 2 → Option Bool) (a : Index 2) : |fullWeight s a| ≤ 1 := by
  rw [fullWeight,Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rcases s i with _|(_|_) <;> norm_num [fullSlope,halfSlope]

theorem full_jet {r B : ℕ} {f : Space 2 → ℝ} (h : JetBound r B f) (s : Fin 2 → Option Bool) :
    JetBound r B (f ∘ fullMap s) := by
  obtain ⟨hv,D,hD,eD,bd⟩ := h
  have inc {u : Space 2} (hu : cube u) : cube (fullMap s u) := full_inside hu
  refine ⟨fun u hu => hv _ (inc hu),fun a u => fullWeight s a * D a (fullMap s u),?_,?_,?_⟩
  · intro a ha x y hx hy t ht
    simp_rw [full_mix]
    have H := (hD a ha _ _ (inc hx) (inc hy) t ht).const_mul (fullWeight s a)
    convert H using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [fullWeight_bump]
    simp only [fullMap]
    ring
  · funext u
    simp [fullWeight,eD]
  intro a ha u hu
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (fullWeight_small ..) (abs_nonneg _)).trans_eq (one_mul _)
    |>.trans (bd _ ha _ (inc hu))

def BufferGuard {n : ℕ} (W : Set (Space 2 → Space n)) (r K B : ℕ) (X : Set (Space n)) :=
  ∃ g : Fin K → Space 2 → Space n, (∀ i j, JetBound r B (fun u => g i u j) ∧ JetBound r B (fun u => g i (twiceArg u) j)) ∧
    ∀ z ∈ X, ∃ i, g i ∈ W ∧ (∀ u, twice u → g i u ∈ X) ∧ ∃ u, cube u ∧ g i u = z

theorem buffer_trace {n r K B : ℕ} {W : Set (Space 2 → Space n)} {X : Set (Space n)}
    (h : Guard W r K B X) : BufferGuard (halfCharts W) r (K*9) B X := by
  classical
  obtain ⟨g,hg,hc⟩ := h
  let J := Fin K × (Fin 2 → Option Bool)
  have card : Fintype.card J = K*9 := by simp [J]
  let e := (Fintype.equivFin J).trans (finCongr card)
  refine ⟨fun i => g (e.symm i).1 ∘ shrink (e.symm i).2,?_,?_⟩
  · intro i j
    refine ⟨shrink_jet (hg _ _) _,?_⟩
    simp only [Function.comp_apply,full_eq]
    exact full_jet (hg _ _) _
  intro z hz
  obtain ⟨i,hw,hi,t,ht,et⟩ := hc _ hz
  obtain ⟨s,v,hv,es⟩ := shrink_cover ht
  refine ⟨e (i,s),⟨g i,hw,s,?_⟩,?_,v,hv,?_⟩
  · simp only [e.symm_apply_apply]
  · intro u hu
    simp only [e.symm_apply_apply,Function.comp_apply]
    exact hi _ (shrink_inside hu)
  simp only [e.symm_apply_apply,Function.comp_apply,es,et]


theorem planar_buffer {I : Type} [Fintype I] {b : Bool} (u : Scalar b)
    {F : (I → ℝ) → Set (Space 2)} (hf : Format b F) {r : ℕ} (hr : 0 < r) :
    ∃ W : Set (Space 2 → Space 2), Catalogue b W ∧
      ∃ K B : ℕ, ∀ x, (∀ z ∈ F x, inBox z) → BufferGuard W r K B (F x) := by
  obtain ⟨W,hw,K,B,h⟩ := Trace14.planar u hf hr
  exact ⟨halfCharts W,half_catalogue hw,K*9,B,fun x hx => buffer_trace (h x hx)⟩
end EAC.ResultI.Count.HP.Uniform.Trace14
end
