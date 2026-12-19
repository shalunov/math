module
public import Places
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {X : Type} [TopologicalSpace X] {n k : ℕ} {A : Rows k n}
  {v : Vec k} {V : Set (Point n)}

/-- A model of the additive curve with its localized Laurent equation.
For an ordinary curve k = 0. A specialized relative curve can have
fixed additive rows and the corresponding fixed torus coset. The
equation is required on arbitrary torus inputs in that coset. -/
structure LaurentModel (X : Type) [TopologicalSpace X]
    (V : Set (Point n)) (A : Rows k n) (v : Vec k) extends Parameters X where
  N : ℕ
  row : Fin N → Row n
  base : Fin N
  normalized : row base = 0
  two : ∃ j, base ≠ j
  x : X → Vec n
  c : Fin N → X → ℂ
  mer : ∀ a i, MeromorphicAt (fun z => x (u a z) i) 0
  coeff : ∀ a i, UnitGerm (c i ∘ u a)
  nonconst : ∀ i j, i ≠ j → ∀ t : ℂ, ¬ ∀ a, ∀ᶠ b in 𝓝[≠] a,
    lin (row i) (x b) - lin (row j) (x b) = t
  oneToOne : ∀ a, ∃ s ∈ 𝓝[≠] (0:ℂ), InjOn (x ∘ u a) s
  equation : ∀ a, ∀ᶠ b in 𝓝[≠] a,
    addMap A (x b) = v ∧ ∀ y, Torus y → monMap A y = expo v →
      (∑ i, c i b * chi (row i) y) = 0 → (x b,y) ∈ V

namespace LaurentModel
variable (L : LaurentModel X V A v) [CompactSpace X] [T1Space X] [PreconnectedSpace X]

def family : CurveFamily X (Fin L.N) where
  toParameters := L.toParameters
  c := L.c
  q i b := lin (L.row i) (L.x b)
  coeff := L.coeff
  phase := by
    intro a i
    exact MeromorphicAt.fun_sum (s := Finset.univ)
      (G := fun j z => (L.row i j : ℂ) * L.x (L.u a z) j)
      fun j _ => (MeromorphicAt.const (L.row i j : ℂ) 0).mul (L.mer a j)
  varies := by
    intro i j hij
    obtain ⟨a,h⟩ := L.toParameters.pole
      (fun b => lin (L.row i) (L.x b) - lin (L.row j) (L.x b)) (L.nonconst i j hij)
    refine ⟨a,fun he => h ?_⟩
    rwa [SamePart,sub_zero]

def point (a : X) (z : ℂ) := L.x (L.u a z⁻¹)

theorem transfer (a : X) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), L.family.S Finset.univ a z = 0 →
      graph (L.x (L.u a z)) ∈ V ∧ addMap A (L.x (L.u a z)) = v := by
  have h := L.equation a
  rw [← L.toParameters.at_zero a,eventually_map] at h
  filter_upwards [h] with z hz
  intro he
  refine ⟨hz.2 _ (expo_torus _) ?_ ?_,hz.1⟩
  · exact (congrArg Prod.snd (graph_map A _)).trans (congrArg expo hz.1)
  · simp only [chi_expo]
    simpa only [CurveFamily.S,exponentialSum,Finset.sum_apply,term] using! he

theorem roots :
    ∃ (a : X) (d : ℕ) (b : Fin L.N → ℂ), 0 < d ∧
      (∀ i, Leading (fun z => lin (L.row i) (L.x (L.u a z))) d (b i)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop, ∃ s : Finset ℂ, c*T^d ≤ s.card ∧
        InjOn (L.point a) s ∧ ∀ z ∈ s, T < ‖z‖ ∧ ‖z‖ < 2*T ∧
          graph (L.point a z) ∈ V ∧ addMap A (L.point a z) = v := by
  obtain ⟨j,hj⟩ := L.two
  have hz (a : X) : SamePart (L.family.p a L.base) 0 := by
    have he : L.family.p a L.base = 0 := by
      funext z
      change lin (L.row L.base) _ = 0
      simp [L.normalized,lin]
    rw [he]
    exact SamePart.refl _
  obtain ⟨a,d,b,hd,hb,_,c,hc,h⟩ := L.family.choose_end Finset.univ
    (Finset.mem_univ L.base) (Finset.mem_univ j) hj hz
  refine ⟨a,d,b,hd,fun i => hb i (Finset.mem_univ i),c,hc,?_⟩
  obtain ⟨S,hS,hi⟩ := L.oneToOne a
  obtain ⟨r,hr,hinc⟩ := Metric.mem_nhdsWithin_iff.mp (inter_mem hS (L.transfer a))
  filter_upwards [h,eventually_gt_atTop r⁻¹] with T ht hT
  obtain ⟨s,hs,hz'⟩ := ht
  have hsub (w) (hw : w ∈ s) : w⁻¹ ∈ ball (0:ℂ) r ∩ {0}ᶜ := by
    have hl := hT.trans (hz' _ hw).1
    have hp := (inv_pos.mpr hr).trans hl
    exact ⟨mem_ball_zero_iff.mpr (by rw [norm_inv]; exact (inv_lt_comm₀ hp hr).mpr hl),
      inv_ne_zero (norm_pos_iff.mp hp)⟩
  refine ⟨s,hs,fun x hx y hy he => inv_injective
    (hi (hinc (hsub x hx)).1 (hinc (hsub y hy)).1 he),?_⟩
  intro z hzs
  obtain ⟨hl,hu,hzero⟩ := hz' z hzs
  exact ⟨hl,hu,(hinc (hsub z hzs)).2 hzero⟩
end LaurentModel
end EAC.ResultI
end
