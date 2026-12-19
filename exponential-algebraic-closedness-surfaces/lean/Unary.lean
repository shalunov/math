module
public import Coordinates
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local

variable {m n w : ℕ}

def line (n : ℕ) (t : ℝ) : Space n := fun _ => t

/-- Scalar fibers of empty interior have uniformly bounded cardinality.
Only parameters for a single fixed formula are shared. -/
def Unary : Prop :=
  ∀ {m : ℕ} {P : Space m → ℝ → Prop}, Binary P →
    ∃ K, ∀ x, interior {t | P x t} = ∅ → Size (P x) K

theorem line_dim {S : Set ℝ} (hs : interior S = ∅) :
    DimLE 0 (line n '' S) := by
  intro s
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  let T := (fun x : Space n => x ∘ s) '' (line n '' S)
  have hz' : z ∈ T := interior_subset hz
  obtain ⟨_,⟨t,ht,rfl⟩,rfl⟩ := hz'
  have ho : IsOpen (line 1 ⁻¹' interior T) :=
    isOpen_interior.preimage (continuous_pi fun _ => continuous_id)
  have sub : line 1 ⁻¹' interior T ⊆ S := by
    intro a ha
    have h : line 1 a ∈ T := interior_subset ha
    obtain ⟨_,⟨b,hb,rfl⟩,e⟩ := h
    exact (show b = a from congrFun e 0) ▸ hb
  have h : t ∈ interior S := interior_maximal sub ho hz
  rw [hs] at h
  exact h

theorem line_family (hn : 0 < n) {P : Space m → ℝ → Prop} (h : Binary P) :
    Family true {S : Set (Space n) | ∃ x, interior {t | P x t} = ∅ ∧ S = line n '' {t | P x t}} := by
  let V := joint (parameters (Fin m)) (vars n)
  have hx : Tuple V Prod.fst := fun i => .var (Or.inl ⟨_,⟨i,rfl⟩,rfl⟩)
  have hy : Tuple V Prod.snd := fun i => .var (Or.inr ⟨_,⟨i,rfl⟩,rfl⟩)
  let j : Fin n := ⟨0,hn⟩
  refine ⟨Fin m,inferInstance,fun x => line n '' {t | P x t},?_,?_⟩
  · have hd : Tuple V (fun a => line n (a.2 j)) := fun _ => hy j
    apply ((h hx (hy j)).conj (same hd hy)).congr
    intro a
    constructor
    · exact fun ⟨ha,e⟩ => ⟨_,ha,e⟩
    rintro ⟨t,ht,e⟩
    simp only [← e]
    exact ⟨ht,rfl⟩
  rintro S ⟨x,_,rfl⟩
  exact ⟨x,rfl⟩

def Parametrizes (n w p : ℕ) :=
  ∀ A : Set (Set (Space n)), Family true A → (∀ X ∈ A, DimLE p X) →
    ImageCharts p (order p w) A (powers (p := p) (b := side p w))

theorem unary_of_charts (hn : 0 < n) (hg : Parametrizes n w 0) : Unary := by
  intro m P hP
  let A := {S : Set (Space n) | ∃ x, interior {t | P x t} = ∅ ∧ S = line n '' {t | P x t}}
  have hd : ∀ S ∈ A, DimLE 0 S := by
    rintro _ ⟨x,hx,rfl⟩
    exact line_dim hx
  have h : ImageCharts 0 (order 0 w) A (powers (p := 0) (b := side 0 w)) :=
    hg A (line_family hn hP) hd
  obtain ⟨K,hK⟩ := h
  refine ⟨K,fun x hx s hs => ?_⟩
  by_cases he : s.Nonempty
  · obtain ⟨t,ht,hmax⟩ := s.exists_max_image (fun y => |y|) he
    let H := |t|+1
    have hh : 0 < H := by unfold H; positivity
    obtain ⟨g,_,hc⟩ := hK _ ⟨x,hx,rfl⟩ H
    have hhit (u : s) : ∃ j, g j 0 = powers H (line n u.val) := by
      have hb (i : Features n 0 (side 0 w)) : |powers H (line n u.val) i| ≤ 1 := by
        simp only [powers,scaled,monomial,line,Finset.abs_prod,abs_pow,abs_div,abs_of_pos hh]
        apply Finset.prod_le_one₀ (fun _ _ => by positivity)
        intro l _
        exact pow_le_one₀ (by positivity) ((div_le_one hh).mpr
          ((hmax _ u.property).trans (le_add_of_nonneg_right zero_le_one)))
      obtain ⟨j,y,_,e⟩ := hc _ ⟨_,hs _ u.property,rfl⟩ hb
      exact ⟨j,(Subsingleton.elim y 0) ▸ e⟩
    choose j hj using hhit
    let i : Features n 0 (side 0 w) :=
      (fun _ => ⟨0,hn⟩,fun _ => ⟨1,by simp [side]⟩)
    have hi : Function.Injective j := by
      intro u v e
      have hv := congrFun ((hj u).symm.trans ((congrArg (fun a => g a 0) e).trans (hj v))) i
      simp only [powers,scaled,monomial,line,i,pow_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Nat.zero_add] at hv
      exact Subtype.ext ((div_left_inj' hh.ne').mp hv)
    simpa using Fintype.card_le_of_injective j hi
  simp [Finset.not_nonempty_iff_eq_empty.mp he]

theorem fiber_finite (u : Unary) {P : Space m → ℝ → Prop} (h : Binary P)
    (x : Space m) (hx : interior {t | P x t} = ∅) : {t | P x t}.Finite := by
  obtain ⟨K,hK⟩ := u h
  by_contra he
  obtain ⟨s,hs,heq⟩ := Set.Infinite.exists_subset_card_eq he (K+1)
  have := hK x hx s (fun _ ha => hs ha)
  omega

end EAC.ResultI.Count.HP.Local
end
