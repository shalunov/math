import MartinLR.Grid.Select
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

variable {P : N M → Prop}

def Miss (P : N M → Prop) (n w : N M) := ∀ i, i < n → ¬P (look w i)

theorem missD {I W : Γ → N M} (u : LocalPred M P) (i : Num A I) (w : Num A W) :
    D A (fun a => Miss P (I a) (W a)) := by
  refine D.allN ?_
  let j := Num.norm (V.last A)
  exact (j.lt i.up).imp (u (w.up.look j)).neg

theorem miss_in (u : LocalPred M P) (n : N M) :
    Inside (fun w => bit (M:=M) (Miss P n w)) :=
  graph_exists (bitD (missD u (Num.const _) (Num.norm (V.root M))))

theorem miss_cons (P : N M → Prop) (n i w : N M) :
    Miss P (S n) (consWord n i w) ↔ ¬P i ∧ Miss P n w := by
  constructor
  · intro h
    refine ⟨by simpa only [cons_head] using h 0 (ltS.mpr (zle _)),fun j hj => ?_⟩
    simpa only [cons_tail _ _ hj] using h (S j) (ltS.mpr (Sle.mpr hj))
  rintro ⟨a,b⟩ j hj
  rcases casesN j with rfl|⟨j,rfl⟩
  · rwa [cons_head]
  have j' := Sle.mp (ltS.mp hj)
  rw [cons_tail _ _ j']
  exact b _ j'

theorem neg_in (u : LocalPred M P) : Inside (fun i => bit (M:=M) (¬P i)) :=
  graph_exists (bitD (u (Num.norm (V.root M))).neg)
theorem pos_in (u : LocalPred M P) : Inside (fun i => bit (M:=M) (P i)) :=
  graph_exists (bitD (u (Num.norm (V.root M))))

theorem independent_misses (u : LocalPred M P) (a n : N M) :
    totalWords a n (fun w => bit (Miss P n w)) =
      volume (sigma a (fun i => bit (¬P i))) n := by
  let b := sigma a (fun i => bit (¬P i))
  apply D.ind (r:=fun n => totalWords a n (fun w => bit (Miss P n w)) = volume b n) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (Energy.wordsD a (X:=fun z w => bit (Miss P (asN M z) w)) i
      (bitD (missD u i.up (Num.norm (V.last _))))).eq (volumeD (Num.const _) i)
  · have z : (fun w => bit (M:=M) (Miss P 0 w)) = fun _ => 1 :=
      funext fun w => bit_eq (fun i h => (lt0 i h).elim)
    rw [z,word_const,times_one,vol0,vol0]
  intro n ih
  rw [words_step (miss_in u _),volS,←ih]
  let R := totalWords a n (fun w => bit (Miss P n w))
  change _ = sigma a (fun i => bit (¬P i))*R
  rw [←sum_rmul (neg_in u)]
  apply congrArg (sigma a)
  funext i
  by_cases h : P i
  · have z : (fun w => bit (M:=M) (Miss P (S n) (consWord n i w))) = fun _ => 0 :=
      funext fun w => bit_ne (fun b => ((miss_cons P n i w).mp b).1 h)
    rw [z,word_const,times_zero,bit_ne (not_not.mpr h),←mul_eq,times0]
  · have z : (fun w => bit (M:=M) (Miss P (S n) (consWord n i w))) =
        fun w => bit (M:=M) (Miss P n w) := by simp only [miss_cons,h,not_false_eq_true,true_and]
    rw [z,bit_eq h,←mul_eq,times_comm,times_one]

theorem partition (u : LocalPred M P) (a : N M) :
    sigma a (fun i => bit (P i)) + sigma a (fun i => bit (¬P i)) = a := by
  rw [←sum_add (pos_in u) (neg_in u)]
  refine (sigma_eq (fnPlus (pos_in u) (neg_in u)) (inside_const 1) ?_).trans (times_one _)
  intro i _
  by_cases h : P i
  · rw [bit_eq h,bit_ne (not_not.mpr h)]
    exact p0 _
  rw [bit_ne h,bit_eq h]
  exact (comm _ _).trans (p0 _)

theorem bernoulli (h : x + b = a) (n : N M) :
    (a + n*x)*volume b n ≤ a*volume a n := by
  apply D.ind (r:=fun i => (a + i*x)*volume b i ≤ a*volume a i) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (timesD ((Num.const _).add (timesD i (Num.const _))) (volumeD (Num.const _) i)).le
      (timesD (Num.const _) (volumeD (Num.const _) i))
  · rw [←mul_eq 0 x,times0,show a+0 = a from p0 _,vol0,vol0]
    exact refl _
  intro j ih
  rw [volS,volS,←mul_eq (S j),timesS,mul_eq,plus_eq]
  have z := mul_lle a ih
  apply ll _ z
  rw [←h]
  exact slack (x*x*volume b j + x*j*x*volume b j) (by grind)

theorem half_block (ha : 0 < a) (h : x + b = a) (g : a ≤ t*x) :
    2 * volume b t ≤ volume a t := by
  apply dropL ha
  have z := mul_rle (add_bound (refl a) g) (volume b t)
  rw [show (a+a)*volume b t = a*(2*volume b t) by grind] at z
  exact ll z (bernoulli h _)

theorem twoS (k : N M) : pow (S k) = 2 * pow k := by
  change stretch 1 (S k) = _
  rw [stretch_s]
  change pow k + pow k = _
  grind

theorem decay (hb : b ≤ a) (d : 2*volume b t ≤ volume a t)
    (l : k*t ≤ n) : pow k * volume b n ≤ volume a n := by
  have e (k : N M) : pow k * volume b (k*t) ≤ volume a (k*t) := by
    apply D.ind (r:=fun j => pow j * volume b (j*t) ≤ volume a (j*t)) _ _ _ k
    · let i := Num.norm (V.root M)
      let j := timesD i (Num.const t)
      exact (timesD (powD i) (volumeD (Num.const _) j)).le (volumeD (Num.const _) j)
    · rw [←mul_eq 0 t,times0,vol0,vol0,←mul_eq,times_one]
      exact Or.inl (stretch_zero _)
    intro j ih
    rw [twoS,←mul_eq (S j),timesS,mul_eq,plus_eq,vol_add,vol_add,
      show 2*pow j*(volume b (j*t)*volume b t) =
        pow j * volume b (j*t) * (2*volume b t) by grind]
    exact ll (mul_rle ih _) (mul_lle _ d)
  obtain ⟨r,rfl⟩ := apart l
  have g : volume b r ≤ volume a r := by
    apply D.ind (r:=fun i => volume b i ≤ volume a i) _ _ _ r
    · let i := Num.norm (V.root M)
      exact (volumeD (Num.const _) i).le (volumeD (Num.const _) i)
    · rw [vol0,vol0];exact refl _
    intro i ih
    rw [volS,volS]
    exact ll (mul_rle hb _) (mul_lle _ ih)
  rw [plus_eq,vol_add,vol_add,
    show pow k * (volume b (k*t) * volume b r) = pow k * volume b (k*t) * volume b r by grind]
  exact ll (mul_rle (e k) _) (mul_lle _ g)

theorem miss_bound (u : LocalPred M P) (ha : 0 < a)
    (h : a ≤ t * sigma a (fun i => bit (P i))) (l : k*t ≤ n) :
    pow k * totalWords a n (fun w => bit (Miss P n w)) ≤ volume a n := by
  rw [independent_misses u]
  have v := partition u a
  exact decay (ll (leQ _ _) (Or.inl v)) (half_block ha v h) l

end MartinLR.Grid
