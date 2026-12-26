import IU642MarkerSmall

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}

def MeetAfter (x y : Real M) (b : N M) := ∀ i, b ≤ i → bit x i = bit y i

theorem diff_far {x y : Real M} {b : N M} (h : ∀ i, b ≤ i → bit x i ≠ bit y i) :
    ¬ Harm x y := by
  intro u
  obtain ⟨l,a⟩ := tail_small u 2
  let k := S (l+b)
  have lk : l ≤ k := ll (leP _ _) (le_of_lt (next _))
  have bk : b ≤ k := ll (leQ _ _) (le_of_lt (next _))
  obtain ⟨r,kr,e⟩ := massEnough (sPos (l+b))
  have low : mass k r ≤ band x y l r := by
    apply inRange kr (P:=fun j => mass k j ≤ band x y l j)
    · unfold mass; mdef
    · rw [massInit]; exact zle _
    intro i ki _ ih
    rw [massSucc ki,bandSucc,ite_eq_right (nlt (ll lk ki)),delta,
      ite_eq_right (h _ (ll bk ki))]
    exact monoL _ (mulMono ih _)
  have gt : fac r < fac r * 2 := by
    rw [mul_two]
    simpa using facPos r
  exact nlt (ll (mulMono (ll e low) _) (a _ (ll lk kr))) gt

theorem same_far {x y : Real M} {b : N M} (h : MeetAfter x y b) : Harm x y := by
  let K := num x y b
  have ub : num x y b ≤ K * fac b := by
    have u : 1 ≤ fac b := Sle.mpr (facPos b)
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left u (zle K))
  refine ⟨K,fun n => ?_⟩
  rcases total n b with e|e
  · exact boundEarlier e ub
  apply (mul_le_mul_iff_left₀ (facPos b)).mp
  rw [bandSplit x y (le_of_lt e),bandZero x y (le_of_lt e) (fun i a _ => h i a),zero_mul,
    add_zero,mulDef,mul_right_comm K]
  exact mulMono ub _

theorem splice_start (y x : Real M) (l : N M) : Agree y (splice y x l) l := by
  intro i hi
  rw [splice_bit,ite_eq_left hi]

theorem splice_end (y x : Real M) (l : N M) : MeetAfter (splice y x l) x l := by
  intro i hi
  rw [splice_bit,ite_eq_right (nlt hi)]

theorem fits_start (w : N M) (x : Real M) (l : N M) (h : lo w ≤ l) :
    Fits (splice (padded w) x l) w :=
  (paddedFits _).transfer (splice_start _ _ _) h

variable {F : Real M → Real M}
def Above (F : Real M → Real M) (v k b : N M) :=
  ∃ x y, Fits x v ∧ Fits y v ∧ MeetAfter x y b ∧
    ∃ n, fac n < num (F x) (F y) n * k

theorem dAbove (df : MapCode F) (v k : N M) (a : Num A i) :
    D A (fun z => Above F v k (i z)) := by
  unfold Above MeetAfter
  apply D.exR; apply D.exR
  have x := (RV.view (V.last A)).up
  have y := RV.view (V.last A.up)
  have n := Num.norm (V.last A.up.up)
  apply D.and (dfits x (Num.const _))
  apply D.and (dfits y (Num.const _))
  apply D.and
  · apply D.allN
    exact (a.up.up.up.le n).imp ((x.up.bit.call n).eq (y.up.bit.call n))
  apply D.exN
  exact (dfac n).lt (dprod (dnum (df x.up) (df y.up) n) (Num.const _))

theorem above_some (cf : Continuous F) (hf : ∀ x y, Harm (F x) (F y) → Harm x y)
    (v k : N M) (hk : 0 < k) : ∃ b, Above F v k b := by
  let x := splice (padded v) (blank M) (lo v)
  let y := splice (padded v) (fullTape M) (lo v)
  have ny : ¬ Harm (F x) (F y) := by
    apply mt (hf x y)
    apply diff_far (b:=lo v)
    intro i hi
    rw [splice_end _ _ _ i hi,splice_end _ _ _ i hi]
    exact bitsApart i
  obtain ⟨n,t⟩ : ∃ n, fac n < num (F x) (F y) n * k := by
    apply Classical.byContradiction
    intro no
    apply ny
    refine ⟨1,fun n => ?_⟩
    rw [mulDef,one_mul]
    have u : num (F x) (F y) n ≤ num (F x) (F y) n * k := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left (show 1 ≤ k from Sle.mpr hk)
        (zle (num (F x) (F y) n)))
    exact ll u (le_of_not_gt (fun a => no ⟨n,a⟩))
  obtain ⟨l,a⟩ := cf y n
  let b := lo v + l
  have fits : Fits y v := fits_start _ _ _ (refl _)
  refine ⟨b,x,splice y x b,fits_start _ _ _ (refl _),
    fits.transfer (splice_start _ _ _) (leP _ _),
    fun i hi => (splice_end _ _ _ i hi).symm,n,?_⟩
  rwa [num_same (show Agree (F x) (F x) n from fun _ _ => rfl)
    (a _ ((splice_start y x b).short (leQ _ _)))] at t

theorem before_join {x y : Real M} {v b : N M} (a : Fits x v) (c : Fits y v)
    (h : b ≤ lo v) (e : MeetAfter x y b) : x = y := by
  apply Real.by_bit
  intro i
  rcases split_lt i (lo v) with t|t
  · exact a.compare c _ t
  exact e i (ll h t)

theorem clip_bound (cf : Continuous F)
    (hf : ∀ x y, Harm (F x) (F y) → Harm x y)
    (df : MapCode F) (v k q : N M) (hk : 0 < k)
    (tiny : ∀ x y, Fits x v → Fits y v → ∀ i, lo v ≤ i → Only x y i →
      ∀ n, num (F x) (F y) n * q ≤ fac n) :
    ∃ b, Above F v k b ∧ ∀ x y, Fits x v → Fits y v → MeetAfter x y b → ∀ n,
      num (F x) (F y) n * k * q ≤ fac n * q + fac n * k := by
  let b := least (Above F v k)
  have u := least_spec (P:=Above F v k) (dAbove df v k (Num.norm (V.root _)))
    (above_some cf hf v k hk)
  have vb : lo v < b := by
    by_contra h
    obtain ⟨x,y,a,c,e,n,z⟩ := u.1
    rw [before_join a c (le_of_not_gt h) e,num_self,zero_mul] at z
    exact lt0 _ z
  obtain ⟨i,t⟩ : ∃ i, b = S i := (casesN b).resolve_left (fun t => lt0 _ (t ▸ vb))
  refine ⟨b,u.1,fun x y a c e n => ?_⟩
  rw [t] at e vb
  let z := splice y x i
  have g : Fits z v := c.transfer (splice_start y x i) (ltS.mp vb)
  have d : num (F x) (F z) n * k ≤ fac n := by
    apply le_of_not_gt
    intro no
    have m : i < b := by rw [t]; exact next _
    exact u.2 i m ⟨x,z,a,g,(fun j h => (splice_end y x i j h).symm),n,no⟩
  have j : Only z y i := by
    intro l h
    rcases split_lt l i with w|w
    · exact (splice_start y x i l w).symm
    have u' := w.resolve_left (Ne.symm h)
    exact (splice_end y x i l w).trans (e l (Sle.mpr u'))
  have p := tiny z y g c i (ltS.mp vb) j n
  calc
    _ ≤ (num (F x) (F z) n + num (F z) (F y) n) * k * q :=
      mulMono (mulMono (num_tri _ _ _ _) _) _
    _ = num (F x) (F z) n * k * q + num (F z) (F y) n * q * k := by ring
    _ ≤ _ := add_le_add (mulMono d _) (mulMono p _)
end IU823FO.CM642
