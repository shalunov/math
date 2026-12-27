import RealSpikeSums1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Norm
open IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}
variable {p Γ : S.{u}}

open scoped Classical
variable {T ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

theorem realRowLength {x' y' : S.{u}} (alg : Algebra D₁) (read : Spikes D₁ E₀)
    (hp : 2 < r₁) (law : R₁.good = Bundle O Θ V bank) (b : TableBank H C N Θ J I Z₀ r bank)
    {axes : DomainsOn V O Θ K} (idx : Cells axes I W)
    (sl : Slice V (N.tick k) Θ S₀ F₀) (edge : pairSet (N.tick k) T ∈ bank)
    (hw : w ∈ O) (hx : x' ∈ S₀) (row : RowFaces V N k Θ F₀ x' l)
    (ty : pairSet x' y' ∈ T) (sum : Images.block (tuple U alg.zero alg.plus alg.negative o Z δ)
      E₀ w (fun i => pairSet (N.tick k) (l i)) (digits k) a) :
    length R₁ r₁ (D₁.val a) = rowLength (normAddGroupNorm ℝ) r₁ V (N.tick k) Θ S₀ F₀ T w l := by
  have hn := (typed b.fn edge).1
  have hk : 1 < k := (N.lt _ _).mp ((b.candidates.arities _).mp hn).2
  obtain ⟨s,f,g,_,p⟩ := slices c axes R₁.omega R₁.down (N.mem k)
  have faces (x) := (sl.face x).trans ((g.face x).symm.trans (p x))
  have hf (i) := (idx.read _ _ _).mpr ⟨hn,(faces _).mp (row i).1,hw⟩
  let E (i) := pt (hf i)
  have shape (i) : (rep (E i)).Equiv (cell (N.tick k) (l i) w) := repPt _
  have inj : Function.Injective E := by
    intro i j h
    exact digitEq row (cellEq ((ptEq (hf i) (hf j)).mp h)).2.1
  have size : (Finset.univ.image E).card = k := by
    rw [Finset.card_image_of_injective _ inj]
    simp [Digit]
  have rateEq (x) (hx : x ∈ Finset.univ.image E) :
      rate R₁ x = (k:ℝ) ^ (-(1/2:ℝ)) := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [rate,degreeAt R₁ law (shape i)]
    rfl
  have nd : (digits k).Nodup := List.nodup_ofFn_ofInjective (fun _ _ e => congrArg ULift.down e)
  have all : (digits.{u} k).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i.down,rfl⟩)
  have val : D₁.val a = ∑ i ∈ Finset.univ.image E, Finsupp.single i 1 := by
    rw [Finset.sum_image inj.injOn,(digitSum alg read hf _ nd sum).2,all]
  rw [val]
  have fn := (b.missed _ _ edge _ _ sl).1
  have unit : normAddGroupNorm ℝ 1 = 1 := show ‖(1 : ℝ)‖ = 1 from norm_one
  have v := rowLength_eq (w := w) (normAddGroupNorm ℝ) unit hp
    c R₁.omega R₁.down (by omega) sl hx row fn (c.down C.reals (typed fn ty).2) ty
  by_cases h : w ∈ y'
  · rw [v.1 h]
    exact IU179.Packing.marked_length (allowed R₁) (rate R₁) r₁ _ (allowedOne R₁) hp
      unit (by omega) size rateEq (fun _ => restrictRow R₁ law b sl edge hx row shape ty h)
  rw [v.2 h]
  exact IU179.Packing.unmarked_length (allowed R₁) (rate R₁) r₁ _ hp unit (by omega) size
    rateEq (rowLegal R₁ law b sl edge hw hx row shape ty h)

end IU1795.Ordinary.Norm
end
