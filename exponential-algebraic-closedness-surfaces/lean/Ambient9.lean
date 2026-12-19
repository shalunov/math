module
public import Scale9
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Geo
open Local
variable {n p r : ℕ}

theorem affine_bound (i : Fin p) (b c : ℝ) (hb : |b| ≤ 2)
    (hf : ∀ x : Space p, cube x → |b * x i + c| ≤ 1) :
    JetBound r 2 (fun x => b * x i + c) := by
  classical
  let D : Data p := fun a x =>
    if a = 0 then b * x i + c else if a = bump 0 i then b else 0
  have hn (k : Fin p) (a : Index p) : bump a k ≠ 0 := by
    intro h
    have e := congrFun h k
    simp [bump] at e
  have he (k : Fin p) : bump (0 : Index p) k = bump 0 i ↔ k = i := by
    constructor
    · intro h
      have h' := congrFun h i
      by_contra hne
      simp [bump,Ne.symm hne] at h'
    exact fun h => by rw [h]
  refine ⟨hf,D,?_,by simp [D],?_⟩
  · intro a ha x y hx hy t ht
    by_cases h : a = 0
    · subst a
      have hv (k : Fin p) : D (bump 0 k) (mix x y t) = if k = i then b else 0 := by
        simp [D,hn,he]
      simp_rw [hv]
      simp only [mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
      have hd := ((((hasDerivAt_id' t).mul_const (y i - x i)).const_add (x i)).const_mul b).add_const c
      simpa [D,mix,mul_comm] using hd
    have hv (k : Fin p) : D (bump a k) (mix x y t) = 0 := by
      have hne : bump a k ≠ bump 0 i := by
        intro eq
        have hm := congrArg massIndex eq
        rw [mass_bump,mass_bump,show massIndex (0 : Index p) = 0 by simp [massIndex]] at hm
        obtain ⟨j,hj⟩ := Function.ne_iff.mp h
        have hl : a j ≤ massIndex a := Finset.single_le_sum (f := a)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        simp only [Pi.zero_apply] at hj
        omega
      simp [D,hn,hne]
    simp_rw [hv]
    simpa [D,h] using hasDerivAt_const t (D a x)
  intro a ha x hx
  simp only [D,Nat.cast_ofNat]
  split
  · linarith [hf x hx]
  split
  · exact hb
  norm_num

def face (i : Option Bool) (t : ℝ) := match i with
  | some true => (1:ℝ)
  | some false => -1
  | none => 2*t - 1

theorem face_bound (r : ℕ) (j : Fin p) (i : Option Bool) :
    JetBound r 2 (fun u : Space p => face i (u j)) := by
  rcases i with _|(_|_)
  · simp only [face,sub_eq_add_neg]
    apply affine_bound _ _ _ (by norm_num)
    intro x hx
    rw [abs_le]
    constructor <;> linarith [(hx j).1,(hx j).2]
  · simpa [face] using (affine_bound (r := r) j 0 (-1) (by norm_num) (by simp))
  simpa [face] using (affine_bound (r := r) j 0 1 (by norm_num) (by simp))

theorem face_onto {x : ℝ} (h : |x| ≤ 1) :
    ∃ i t, (0 < t ∧ t < 1) ∧ face i t = x := by
  obtain ⟨ha,hb⟩ := abs_le.mp h
  rcases ha.eq_or_lt with e|ha
  · exact ⟨some false,1/2,by norm_num,e⟩
  rcases hb.eq_or_lt with e|hb
  · exact ⟨some true,1/2,by norm_num,e.symm⟩
  exact ⟨none,(x+1)/2,⟨by linarith,by linarith⟩,by simp [face]; ring⟩

/-- The top dimension needs no uniform smooth parametrization input. -/
theorem ambient_charts (n r : ℕ) : UnitCharts n n r := by
  classical
  intro A _ _ hb
  let J := Fin n → Option Bool
  let e := Fintype.equivFin J
  refine ⟨Fintype.card J,2,fun X hx =>
    ⟨fun i u j => face (e.symm i j) (u j),fun i j => face_bound r j _,?_⟩⟩
  intro x h
  choose i y hy he using fun j => face_onto (hb X hx x h j)
  refine ⟨e i,y,hy,?_⟩
  funext j
  simpa only [Equiv.symm_apply_apply] using he j

end EAC.ResultI.Count.HP.Geo
end
