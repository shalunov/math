module
public import PositiveBase14
public import DominantGate14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Uniform.Exact14
open Geo SurfaceCount SurfaceSigns
variable {I : Type} {b : Bool} {r : ℕ}
def proj (F : (I → ℝ) → Set (Space 3)) (x : I → ℝ) :=
  {z : Space 2 | ∃ y, Local.put y z ∈ F x}
theorem proj_def {F : (I → ℝ) → Set (Space 3)} (hf : Format b F) : Format b (proj F) := by
  let U := joint (parameters I) (vars 2)
  have hd : V b U Prod.fst := fun i => .var (.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hz : V b U Prod.snd := fun j => .var (.inr ⟨_,⟨j,rfl⟩,rfl⟩)
  change Form b U (fun z => ∃ v, Local.put v z.2 ∈ F z.1)
  apply ex (fun (a : (I → ℝ) × Space 2) y => Local.put y a.2 ∈ F a.1)
  exact evalFormat hf (wv hd) (putTerms (fresh b _) (wv hz))

theorem projected_base [Fintype I] (u : Scalar b) {F : (I → ℝ) → Set (Space 3)}
    (hf : Format b F) (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, (∀ z ∈ F x, inBox z) → GuardedCover 2 r K B (proj F x) := by
  obtain ⟨K,B,h⟩ := planar u (proj_def hf) hr
  refine ⟨K,B,fun x hb => h _ ?_⟩
  rintro z ⟨v,hv⟩ j
  exact hb _ hv j.succ

theorem simple_root_bases [Fintype I] (q : Equation I 2) (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, GuardedCover 2 r K B (proj (SurfaceSigns.regular q) x) := by
  obtain ⟨K,B,h⟩ := projected_base scalar_false (regularFormat q) hr
  exact ⟨K,B,fun x => h x (fun _ hz => hz.1)⟩

/-- Optional extra restrictions may isolate a root rank, slope sector,
or signs of derivatives. The atlas cannot leave their projection. -/
theorem restricted_root_bases [Fintype I] (q : Equation I 2) {F : (I → ℝ) → Set (Space 3)}
    (hf : Format false F) (hr : 0 < r) :
    ∃ K B : ℕ, ∀ x, GuardedCover 2 r K B (proj (fun x => SurfaceSigns.regular q x ∩ F x) x) := by
  obtain ⟨K,B,h⟩ := projected_base (F := fun x => SurfaceSigns.regular q x ∩ F x) scalar_false ((regularFormat q).conj hf) hr
  exact ⟨K,B,fun x => h x (fun _ hz => hz.1.1)⟩

def twice (u : Space 2) : Prop := ∀ j, u j ∈ Ioo (0:ℝ) 2
def halfSlope : Option Bool → ℝ
  | none => 0
  | some false => 1/2
  | some true => -1/2
def halfOffset : Option Bool → ℝ
  | none => 1/2
  | some false => 0
  | some true => 1
def shrink (s : Fin 2 → Option Bool) (u : Space 2) : Space 2 :=
  fun j => halfOffset (s j) + halfSlope (s j)*u j

theorem shrink_inside {s : Fin 2 → Option Bool} {u : Space 2} (hu : twice u) : cube (shrink s u) := by
  intro j
  have H := hu j
  unfold shrink
  rcases s j with _|(_|_)
  · change 0 < 1/2 + 0*u j ∧ 1/2+0*u j < 1
    constructor <;> linarith
  · change 0 < 0+(1/2)*u j ∧ 0+(1/2)*u j < 1
    constructor <;> linarith [H.1,H.2]
  change 0 < 1+(-1/2)*u j ∧ 1+(-1/2)*u j < 1
  constructor <;> linarith [H.1,H.2]

theorem shrink_cover {u : Space 2} (hu : cube u) : ∃ s v, cube v ∧ shrink s v = u := by
  have H (j : Fin 2) : ∃ s v, v ∈ Ioo (0:ℝ) 1 ∧ halfOffset s + halfSlope s*v = u j := by
    rcases lt_trichotomy (u j) (1/2) with h|h|h
    · exact ⟨some false,2*u j,⟨by linarith [(hu j).1],by linarith⟩,by simp [halfOffset,halfSlope] <;> ring⟩
    · exact ⟨none,1/2,by norm_num,by simpa [halfOffset,halfSlope] using h.symm⟩
    exact ⟨some true,2*(1-u j),⟨by linarith [(hu j).2],by linarith⟩,by simp [halfOffset,halfSlope] <;> ring⟩
  choose s v hv he using H
  exact ⟨s,v,hv,funext he⟩

theorem shrink_mix (s : Fin 2 → Option Bool) (x y : Space 2) (t : ℝ) :
    shrink s (mix x y t) = mix (shrink s x) (shrink s y) t := by
  funext j
  simp [shrink,mix]
  ring

def diagWeight (s : Fin 2 → Option Bool) (a : Index 2) : ℝ := ∏ j, halfSlope (s j)^(a j)
theorem weight_bump (s : Fin 2 → Option Bool) (a : Index 2) (j : Fin 2) :
    diagWeight s (bump a j) = diagWeight s a * halfSlope (s j) := by
  calc
    _ = ∏ k, halfSlope (s k)^(a k) * (if k=j then halfSlope (s k) else 1) := by
      apply Finset.prod_congr rfl; intro k _
      by_cases he : k=j <;> simp [bump,he,pow_succ]
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [diagWeight]
theorem weight_small (s : Fin 2 → Option Bool) (a : Index 2) : |diagWeight s a| ≤ 1 := by
  rw [diagWeight,Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [abs_pow]
  apply pow_le_one₀ (abs_nonneg _)
  rcases s i with _|(_|_) <;> norm_num [halfSlope]

theorem shrink_jet {r B : ℕ} {f : Space 2 → ℝ} (h : JetBound r B f) (s : Fin 2 → Option Bool) :
    JetBound r B (f ∘ shrink s) := by
  obtain ⟨hv,D,hD,eD,bd⟩ := h
  have inc {u : Space 2} (hu : cube u) : cube (shrink s u) := shrink_inside
    (fun j => ⟨(hu j).1,(hu j).2.trans (by norm_num)⟩)
  refine ⟨fun u hu => hv _ (inc hu),fun a u => diagWeight s a * D a (shrink s u),?_,?_,?_⟩
  · intro a ha x y hx hy t ht
    simp_rw [shrink_mix]
    have H := (hD a ha _ _ (inc hx) (inc hy) t ht).const_mul (diagWeight s a)
    convert H using 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [weight_bump]
    simp only [shrink]
    ring
  · funext u
    simp [diagWeight,eD]
  intro a ha u hu
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_right (weight_small ..) (abs_nonneg _)).trans_eq (one_mul _)
    |>.trans (bd _ ha _ (inc hu))

def DoubleCover {n : ℕ} (r K B : ℕ) (X : Set (Space n)) :=
  ∃ g : Fin K → Space 2 → Space n, (∀ i j, JetBound r B (fun u => g i u j)) ∧
    ∀ z ∈ X, ∃ i, (∀ u, twice u → g i u ∈ X) ∧ ∃ u, cube u ∧ g i u = z

theorem double_cover {n r K B : ℕ} {X : Set (Space n)} (h : GuardedCover 2 r K B X) :
    DoubleCover r (K*9) B X := by
  classical
  obtain ⟨g,hg,hc⟩ := h
  let J := Fin K × (Fin 2 → Option Bool)
  have card : Fintype.card J = K*9 := by simp [J]
  let e := (Fintype.equivFin J).trans (finCongr card)
  refine ⟨fun i => g (e.symm i).1 ∘ shrink (e.symm i).2,?_,?_⟩
  · intro i j
    exact shrink_jet (hg _ _) _
  intro z hz
  obtain ⟨i,hi,t,ht,et⟩ := hc _ hz
  obtain ⟨s,v,hv,es⟩ := shrink_cover ht
  refine ⟨e (i,s),?_,v,hv,?_⟩
  · intro u hu
    simp only [e.symm_apply_apply,Function.comp_apply]
    exact hi _ (shrink_inside hu)
  simp only [e.symm_apply_apply,Function.comp_apply,es,et]
end EAC.ResultI.Count.HP.Uniform.Exact14
end
