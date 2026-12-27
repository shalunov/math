import ConePlayFixed824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
set_option maxRecDepth 5500
open IU16410 IU823FO IU821FO IU8111 IU8111DC.Packed IU824Pick
noncomputable section
namespace Brief824.Degree.ConeMachine
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ} {a : Γ → Real M} {i j : Γ → N M}

/-- Binary numeral 1, n zeroes, a separator 1, then the first i bits of x. -/
def stamp (x : Real M) (n : N M) := iter (S (ev (pow n))) (branch x)

theorem powerD (d : Num A i) : Num A (fun t => pow (i t)) := stretchD (Num.const 1) d

theorem stampD (x : RV A a) (n : Num A i) (m : Num A j) :
    Num A (fun z => stamp (a z) (i z) (j z)) := by
  let d := Num.norm (V.last A.up)
  exact Num.iter (s:=fun z => branch (a z)) ((powerD n).add (powerD n)).s m
    ((d.add d).add (x.up.up.bit.call (Num.norm (V.last A)).up))

theorem stamp0 (x : Real M) (n : N M) : stamp x n 0 = S (ev (pow n)) := iter_zero _ (branchStep x)
theorem stampS (x : Real M) (n m : N M) :
    stamp x n (S m) = plus (ev (stamp x n m)) (bit x m) := iter_succ _ (branchStep x) _

theorem stamp_split (x : Real M) (n m : N M) :
    div2 (stamp x n (S m)) = cp (stamp x n m) (bit x m) := by
  rw [stampS]
  rcases bits x m with t|t
  · rw [t,p0,div_even]
  · rw [t,show (1 : N M) = S 0 from rfl,ps,p0,div_odd]
    rfl

theorem nonzero_stamp (x : Real M) (n m : N M) : stamp x n m ≠ 0 := by
  apply D.ind (r:=fun i => stamp x n i ≠ 0) _ _ _ m
  · exact ((stampD (RV.const _) (Num.const _) (Num.norm (V.root _))).eq (Num.const _)).neg
  · rw [stamp0]; exact sn _
  intro i ih e
  have t := stamp_split x n i
  rw [e,← ev0,div_even] at t
  exact ih (by simpa only [lo_cp] using congrArg lo t.symm)

theorem powS (n : N M) : pow (S n) = ev (pow n) := stretch_s 1 n
theorem pow0 : pow (0 : N M) = 1 := stretch_zero 1
theorem pow_ne (n : N M) : pow n ≠ 0 := Ne.symm (ne_of_lt (pow_pos n))
theorem even_ne_one (n : N M) : ev n ≠ 1 := by
  intro e
  have t := div_even n
  rw [e,show (1 : N M) = S (ev 0) from by rw [ev0]; rfl,div_odd] at t
  exact nz (by simpa only [hi_cp] using congrArg hi t)

theorem power_inj (n m : N M) (e : pow n = pow m) : n = m := by
  apply D.ind (r:=fun i => ∀ j, pow i = pow j → i = j) _ _ _ n m e
  · apply D.allN
    let i := (Num.norm (V.root M)).up
    let j := Num.norm (V.last (base M))
    exact ((powerD i).eq (powerD j)).imp (i.eq j)
  · intro j t
    rcases casesN j with rfl|⟨k,rfl⟩
    · rfl
    · rw [pow0,powS] at t
      exact False.elim (even_ne_one _ t.symm)
  intro i ih j t
  rcases casesN j with rfl|⟨k,rfl⟩
  · rw [pow0,powS] at t
    exact False.elim (even_ne_one _ t)
  rw [powS,powS] at t
  exact congrArg S (ih k (by simpa only [div_even,lo_cp] using congrArg (fun i => lo (div2 i)) t))

theorem stamp_ne_pow (x : Real M) (n i m : N M) : stamp x n i ≠ pow m := by
  apply D.ind (r:=fun i => ∀ m, stamp x n i ≠ pow m) _ _ _ i m
  · apply D.allN
    exact ((stampD (RV.const _) (Num.const _) (Num.norm (V.root _)).up).eq
      (powerD (Num.norm (V.last _)))).neg
  · intro j t
    rw [stamp0] at t
    have b := congrArg div2 t
    rcases casesN j with rfl|⟨k,rfl⟩
    · rw [pow0,show (1 : N M) = S (ev 0) from by rw [ev0]; rfl,div_odd,div_odd] at b
      exact pow_ne n (by simpa only [lo_cp] using congrArg lo b)
    · rw [powS,div_even,div_odd] at b
      exact nz (by simpa only [hi_cp] using congrArg hi b)
  intro j ih k t
  have b := stamp_split x n j
  rw [t] at b
  rcases casesN k with rfl|⟨l,rfl⟩
  · rw [pow0,show (1 : N M) = S (ev 0) from by rw [ev0]; rfl,div_odd] at b
    exact nonzero_stamp _ _ _ (by simpa only [lo_cp] using congrArg lo b.symm)
  · rw [powS,div_even] at b
    exact ih l (by simpa only [lo_cp] using congrArg lo b.symm)

theorem nonroot_stamp (x y : Real M) (n m i : N M) : stamp x n (S i) ≠ stamp y m 0 := by
  intro e
  have t := stamp_split x n i
  rw [e,stamp0,div_odd] at t
  exact stamp_ne_pow x n i m (by simpa only [lo_cp] using congrArg lo t.symm)

theorem stamp_inj (x y : Real M) (n m i j : N M) (e : stamp x n i = stamp y m j) :
    n = m ∧ i = j ∧ Agree x y i := by
  apply D.ind (r:=fun i => ∀ j, stamp x n i = stamp y m j → n = m ∧ i = j ∧ Agree x y i) _ _ _ i j e
  · apply D.allN
    let i := (Num.norm (V.root M)).up
    let j := Num.norm (V.last (base M))
    exact ((stampD (RV.const _) (Num.const _) i).eq (stampD (RV.const _) (Num.const _) j)).imp
      (((Num.const n).eq (Num.const m)).and ((i.eq j).and (agreeD (RV.const _) (RV.const _) i)))
  · intro j t
    rcases casesN j with rfl|⟨k,rfl⟩
    · rw [stamp0,stamp0] at t
      exact ⟨power_inj _ _ (by simpa only [div_odd,lo_cp] using congrArg (fun k => lo (div2 k)) t),
        rfl,fun _ l => False.elim (lt0 _ l)⟩
    · exact False.elim (nonroot_stamp _ _ _ _ _ t.symm)
  intro i ih j t
  rcases casesN j with rfl|⟨k,rfl⟩
  · exact False.elim (nonroot_stamp _ _ _ _ _ t)
  have a := (stamp_split x n i).symm.trans ((congrArg div2 t).trans (stamp_split y m k))
  have b := congrArg lo a
  have c := congrArg hi a
  simp only [lo_cp,hi_cp] at b c
  obtain ⟨eq,rfl,u⟩ := ih k b
  refine ⟨eq,rfl,?_⟩
  intro l d
  rcases ltS.mp d with rfl|s
  · exact c
  exact u l s
end Brief824.Degree.ConeMachine
