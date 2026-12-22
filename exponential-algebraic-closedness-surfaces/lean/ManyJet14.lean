module
public import FiniteInterchange14
public import StrongChart14
public import Mathlib.Data.List.Count
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Geo.ManyJet14
open HorizontalChain14 Uniform.SurfaceSigns

/-- All genuine coordinate derivative words commute at a finite smoothness
order exactly equal to their length. The dimension is arbitrary. -/
theorem mixed_perm {D : Set (Space p)} {F : Space p → ℝ} (hD : IsOpen D)
    {w v : List (Fin p)} (e : w.Perm v) (h : Smooth w.length F D) :
    EqOn (Uniform.SurfaceSigns.mixed F w) (Uniform.SurfaceSigns.mixed F v) D := by
  induction e with
  | nil => exact fun _ _ => rfl
  | cons i e ih =>
    intro z hz
    exact delta_congr_on hD (ih (h.lower (by simp))) hz i
  | swap i j w =>
    have hs : Smooth 2 (Uniform.SurfaceSigns.mixed F w) D :=
      Smooth.mixed hD _ (h.lower (by simp))
    intro z hz
    exact swap_delta hD hs hz j i
  | trans e f ih jf =>
    exact (ih h).trans (jf (h.lower e.length_eq.ge))

/-- A reproducible mixed word representative for each rectangular index. -/
def letters : (p : ℕ) → Index p → List (Fin p)
  | 0,_ => []
  | p+1,a => List.replicate (a 0) 0 ++ (letters p (fun i => a i.succ)).map Fin.succ

theorem letters_count (p : ℕ) (a : Index p) (i : Fin p) : (letters p a).count i = a i := by
  induction p with
  | zero => exact Fin.elim0 i
  | succ p ih =>
    cases i using Fin.cases with
    | zero =>
      have h0 : (0 : Fin (p+1)) ∉ (letters p (fun i => a i.succ)).map Fin.succ := by simp
      simp [letters,List.count_eq_zero.mpr h0]
    | succ i =>
      rw [letters,List.count_append,List.count_map_of_injective _ Fin.succ (Fin.succ_injective _),ih]
      simp [List.count_replicate,Ne.symm (Fin.succ_ne_zero i)]

theorem length_letters (p r : ℕ) (a : Index p) (h : ∀ i, a i ≤ r) :
    (letters p a).length ≤ p*r := by
  induction p with
  | zero => simp [letters]
  | succ p ih =>
    have h' := ih (fun i => a i.succ) (fun i => h i.succ)
    simp only [letters,List.length_append,List.length_replicate,List.length_map,Nat.succ_mul]
    have := h 0; omega

theorem letters_bump (a : Index p) (j : Fin p) :
    (j :: letters p a).Perm (letters p (bump a j)) := by
  apply List.perm_iff_count.mpr
  intro i
  simp only [List.count_cons,letters_count,bump]
  by_cases e : i=j
  · subst i;simp
  simp [e,Ne.symm e]

theorem letters_zero (p : ℕ) : letters p 0 = [] := by
  apply List.length_eq_zero_iff.mp
  have h := length_letters p 0 0 (by simp)
  simpa using h

/-- Convert true rectangular mixed derivative estimates into the exact
EAC strong jet in any source dimension. No recurrence is lost on the faces
of the multi-index box, and all data are actual ordered derivatives. -/
theorem strong_of_words {p r B : ℕ} {F : Space p → ℝ}
    (hs : Smooth (p*r+1) F {z | cube z}) (hv : ∀ z, cube z → |F z| ≤ 1)
    (hb : ∀ a : Index p, (∀ i, a i ≤ r) → ∀ z, cube z →
      |Uniform.SurfaceSigns.mixed F (letters p a) z| ≤ B) : StrongJetBound r B F := by
  let T : Data p := fun a => Uniform.SurfaceSigns.mixed F (letters p a)
  refine ⟨hv,T,?_,by simp only [T,letters_zero,Uniform.SurfaceSigns.mixed],hb⟩
  intro a ha x y hx hy _ t ht
  let z := mix x y t
  have hz : cube z := segment hx hy ht
  have hl := length_letters p r a ha
  have h1 : Smooth 1 (T a) {z | cube z} :=
    Smooth.mixed (cube_open p) _ (hs.lower (by omega))
  have hd := (h1 z hz).differentiableAt (by simp)
  have hm : HasDerivAt (mix x y) (y-x) t := by
    apply hasDerivAt_pi.mpr; intro i
    simpa only [mix,Pi.sub_apply,one_mul] using (((hasDerivAt_id' t).mul_const (y i-x i)).const_add (x i))
  have HH j : (fderiv ℝ (T a) z) (axis j) = T (bump a j) z := by
    change Uniform.SurfaceSigns.part (T a) z j = _
    rw [← delta_eq_part hd]
    exact mixed_perm (cube_open p) (letters_bump a j) (hs.lower (by simpa using Nat.succ_le_succ hl)) hz
  have out := hd.hasFDerivAt.comp_hasDerivAt t hm
  rw [Uniform.Slope14.linear_expand] at out
  simp_rw [HH] at out
  exact out

end EAC.ResultI.Count.HP.Geo.ManyJet14
