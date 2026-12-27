import IURefinement

/-! One concrete orbit-tuple refinement, at arbitrary alphabet sizes, with a fresh
Feldman pattern for every occurrence. All positions and ranks are finite. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Symbolic.Expansion
open Feldman Refinement

structure Sizes where
  N : ℕ
  H : ℕ
  V : ℕ
  scale : ℕ
  scale_pos : 0 < scale
  large : 8 ≤ N
  ph : 0 < H
  pv : 0 < V

variable (S : Sizes) (D K : ℕ)

def letters := S.N * (S.H*S.V)
def B := span S.N (K*D) 1
def M := K*D*(B S D K*(S.H*S.H))
def L := span S.V (M S D K) S.scale
def W := (S.H*S.H)*L S D K
def width := B S D K * W S D K

theorem span_pow (n t : ℕ) : n^2 ∣ span n t 1 := by
  unfold span digits; rw [mul_one]; exact pow_dvd_pow n (by omega)

theorem width_multiple : (letters S)^2 * S.scale ∣ width S D K := by
  unfold letters width W
  rw [mul_pow,mul_pow,pow_two S.H]
  rw [mul_assoc (S.N^2),mul_assoc (S.H*S.H)]
  apply Nat.mul_dvd_mul (span_pow _ _)
  apply Nat.mul_dvd_mul (dvd_refl _)
  exact Nat.mul_dvd_mul (pow_dvd_pow _ (by unfold digits; omega)) (dvd_refl _)

theorem width_dvd : (letters S)^2 ∣ width S D K :=
  dvd_trans (dvd_mul_right _ _) (width_multiple S D K)

theorem Bpos : 0 < B S D K := by
  have h := S.large
  exact Nat.mul_pos (pow_pos (by omega : 0 < S.N) _) one_pos

theorem Wpos : 0 < W S D K :=
  Nat.mul_pos (Nat.mul_pos S.ph S.ph) (Nat.mul_pos (pow_pos S.pv _) S.scale_pos)

theorem width_pos : 0 < width S D K := Nat.mul_pos (Bpos S D K) (Wpos S D K)

abbrev Tuple := Fin S.N × Fin S.H × Fin S.V
def pack : Tuple S ≃ Fin (letters S) :=
  (prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

abbrev Index := Fin (B S D K) × Fin (S.H*S.H) × Fin (L S D K)
def unpackSlot : Fin (width S D K) ≃ Index S D K :=
  finProdFinEquiv.symm.trans (prodCongr (Equiv.refl _) finProdFinEquiv.symm)

variable {D K}

def fineIndex (a : Fin K) (d : Fin D) (b : Fin (B S D K)) (k : Fin (S.H*S.H)) :
    Fin (M S D K) := finProdFinEquiv (rank a d,finProdFinEquiv (b,k))

theorem fresh (a : Fin K) {d e : Fin D} (hne : d ≠ e)
    (b : Fin (B S D K)) (k : Fin (S.H*S.H)) :
    fineIndex S a d b k ≠ fineIndex S a e b k := by
  intro he
  exact hne (rank_inj (Prod.mk.inj (finProdFinEquiv.injective he)).1).2

def segment (a : Fin K) (d : Fin D) (c : Fin (width S D K)) : Fin (letters S) :=
  pack S (full (s := S.V) (T := S.scale) (pattern (rank a d)) d.val (fineIndex S a d)
    (unpackSlot S D K c))

def row (a : Fin K) (i : Fin (D * width S D K)) : Fin (letters S) :=
  segment S a i.divNat i.modNat

theorem row_at (a : Fin K) (d : Fin D) (c : Fin (width S D K)) :
    row S a (finProdFinEquiv (d,c)) = segment S a d c := by
  change segment S a (finProdFinEquiv.symm (finProdFinEquiv (d,c))).1
    (finProdFinEquiv.symm (finProdFinEquiv (d,c))).2 = _
  rw [symm_apply_apply]

theorem flat_segment (a : Fin K) (d : Fin D) : Flat (segment S a d) :=
  ((marginal_full (s := S.V) (T := S.scale)
    (marginal (s := S.N) (T := 1) (rank a d)) d.val (fineIndex S a d)).reindex
    (unpackSlot S D K)).rename (pack S)

theorem flat_row (a : Fin K) : Flat (row S (D := D) a) :=
  (flat_rows (flat_segment S (D := D) a)).reindex finProdFinEquiv.symm

theorem joint_segment (a : Fin K) {d e : Fin D} (h : d.val%2 ≠ e.val%2) :
    Flat fun c => (segment S a d c,segment S a e c) := by
  have hd : d ≠ e := by intro he; subst e; contradiction
  have hr := joint (s := S.N) (T := 1) (r := rank a d) (t := rank a e)
    (fun he => hd (rank_inj he).2)
  have hj := joint_full (s := S.V) (T := S.scale) hr h (fresh S a hd)
  exact (hj.reindex (unpackSlot S D K)).rename (prodCongr (pack S) (pack S))

theorem joint_size (a : Fin K) (d : Fin D) (he : Even D) (x y : Fin (letters S)) :
    Fintype.card {c : Fin (width S D K) //
      (row S a (finProdFinEquiv (d,c)),row S a (finProdFinEquiv (finRotate D d,c))) = (x,y)} =
      width S D K / letters S ^ 2 := by
  simp_rw [row_at]
  have hj := joint_segment S a (cyclic (d := d) he) (x,y)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← sq] at hj
  have hp : 0 < letters S := Nat.mul_pos (by have := S.large;omega) (Nat.mul_pos S.ph S.pv)
  exact Nat.eq_div_of_mul_eq_left (pow_pos hp _).ne' hj

/-- The coarse class is the first component. Coarse letters repeat exactly W times
without disturbing their order. -/
theorem projected (a : Fin K) (i : Fin (D*width S D K)) :
    ((pack S).symm (row S a i)).1.val = raw S.N 1 D a (i.val / W S D K) := by
  unfold row segment
  rw [symm_apply_apply]
  change (pattern (rank a i.divNat) (Fin.divNat (n := W S D K) i.modNat)).val = _
  rw [formula]
  simp only [raw,letter,run,rank,finProdFinEquiv_apply_val,Fin.divNat,Fin.modNat,width,B]
  rw [Nat.mod_mul_left_div_self,Nat.div_div_eq_div_mul i.val (W S D K),mul_comm (W S D K)]

theorem row_inj (hD : 4 ≤ D) :
    Injective (row S (D := D) (K := K)) := by
  intro a b he
  let C := B S D K
  have hw := Wpos S D K
  refine (recognisable S.large (by decide : 0 < 1) hD a b 0
    (by rw [zero_add]; exact Nat.le_mul_of_pos_left _ (by omega)) ?_).1
  intro l hl
  have hlt : l < D*C := lt_of_lt_of_le hl (Nat.le_mul_of_pos_left _ (by omega))
  let i : Fin (D*width S D K) := ⟨l*W S D K,by
    unfold width;rw [← mul_assoc];exact Nat.mul_lt_mul_of_pos_right hlt hw⟩
  have h := congrArg (fun z => ((pack S).symm z).1.val) (congrFun he i)
  rw [projected,projected,show i.val / W S D K = l from Nat.mul_div_cancel _ hw] at h
  rw [zero_add]
  exact h


theorem readable (hD : 4 ≤ D) (a b : Fin K) {u m : ℕ}
    (hu : 0 < u) (hend : u+m ≤ D*width S D K) (hm : (D*width S D K)/2 ≤ m) :
    ∃ i : Fin m, row S a (D := D) ⟨u+i.val,by omega⟩ ≠ row S b (D := D) ⟨i.val,by omega⟩ := by
  by_contra! he
  have hh (x : ℕ) (hx : x < m) :
      raw S.N 1 D a ((u+x) / W S D K) = raw S.N 1 D b (x / W S D K) := by
    have h := congrArg (fun z => ((pack S).symm z).1.val) (he ⟨x,hx⟩)
    rw [projected,projected] at h
    exact h
  let C := B S D K
  let w := W S D K
  have hw : 0 < w := Wpos S D K
  have hC : 0 < C := Bpos S D K
  have hlen : C*w ≤ m := by
    change D*(C*w)/2 ≤ m at hm
    have h := Nat.mul_le_mul_right (C*w) hD
    omega
  have hbound : u/w + C ≤ D*C := by
    apply Nat.le_of_mul_le_mul_right _ hw
    rw [add_mul,mul_assoc]
    have h := Nat.div_mul_le_self u w
    change u+m ≤ D*(C*w) at hend
    omega
  have hmay := recognisable S.large (by decide : 0 < 1) hD a b (u/w) hbound
    (fun l hl => by
      have h := hh (l*w) ((Nat.mul_lt_mul_of_pos_right hl hw).trans_le hlen)
      change raw S.N 1 D a ((u+l*w) / w) = raw S.N 1 D b (l*w / w) at h
      rwa [Nat.add_mul_div_right u l hw,Nat.mul_div_cancel _ hw] at h)
  obtain ⟨rfl,hsmall⟩ := hmay
  have hlt : u < w := (Nat.div_eq_zero_iff_lt hw).mp hsmall
  let d : Fin D := ⟨0,by omega⟩
  let r := run S.N 1 (rank a d).val
  have hp : 0 < S.N := lt_of_lt_of_le (by decide) S.large
  have hr : 0 < r := runs_pos hp (by decide) _
  have hrc : r < C := by
    have h := many_runs (T := 1) hp (rank a d)
    have two : 2 ≤ S.N^3 := le_trans (by decide : 2 ≤ (8:ℕ)^3) (Nat.pow_le_pow_left S.large _)
    change S.N^3*r ≤ C at h
    linarith [Nat.mul_le_mul_right r two]
  have hmul : w ≤ r*w := Nat.le_mul_of_pos_left _ hr
  have hrw : r*w ≤ m := (Nat.mul_le_mul_right w hrc.le).trans hlen
  have h := hh (r*w-u) (by omega)
  change raw S.N 1 D a ((u+(r*w-u))/w) = raw S.N 1 D a ((r*w-u)/w) at h
  have hsucc : w*(r-1)+w = r*w := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel hr,mul_comm]
  have hprev : (r*w-u)/w = r-1 :=
    ((Nat.div_mod_unique hw (a := r*w-u) (d := r-1) (c := w-u)).mpr
      ⟨by omega,by omega⟩).1
  rw [Nat.add_sub_of_le (by omega : u ≤ r*w),Nat.mul_div_cancel _ hw,hprev] at h
  have hx (z : ℕ) (hz : z < C) : raw S.N 1 D a z = letter S.N r z := by
    simpa only [d,mul_zero,zero_add,r] using raw_eq a d hz
  rw [hx _ hrc,hx (r-1) (by omega),letter,letter,Nat.div_self hr,
    Nat.mod_eq_of_lt (by have := S.large;omega : 1 < S.N),
    Nat.div_eq_of_lt (by omega : r-1 < r),Nat.zero_mod] at h
  contradiction

end ToralAbC.Symbolic.Expansion
