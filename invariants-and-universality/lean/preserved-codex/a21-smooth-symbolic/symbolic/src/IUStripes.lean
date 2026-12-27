import IUMatching

/-! Concatenation of distinct ascending Feldman patterns and exact half-overlap exclusion.
The order inside each stripe is the ordinary order on the natural numbers. -/
noncomputable section
open Function Equiv
namespace ToralAbC.Symbolic.Feldman

variable {s T K D : ℕ}
def rank (a : Fin K) (d : Fin D) : Fin (K*D) := finProdFinEquiv (a,d)

theorem rank_inj {a b : Fin K} {d e : Fin D} (h : rank a d = rank b e) :
    a = b ∧ d = e := Prod.mk.inj (finProdFinEquiv.injective h)

def pre (a : Fin K) (i : Fin (D * span s (K*D) T)) : Fin s :=
  pattern (rank a i.divNat) i.modNat

theorem pre_flat (a : Fin K) : Flat (pre (s := s) (T := T) (D := D) a) :=
  (flat_rows (f := fun d : Fin D => pattern (s := s) (T := T) (rank a d))
    (fun _ => marginal _)).reindex finProdFinEquiv.symm

theorem pre_pair (a : Fin K) {d e : Fin D} (h : d ≠ e) :
    Flat (fun c : Fin (span s (K*D) T) =>
      (pre a (finProdFinEquiv (d,c)),pre a (finProdFinEquiv (e,c)))) := by
  have hd : rank a d ≠ rank a e := fun he => h (rank_inj he).2
  have he (i : Fin D) (c : Fin (span s (K*D) T)) :
      pre a (finProdFinEquiv (i,c)) = pattern (rank a i) c := by
    have ht := finProdFinEquiv.symm_apply_apply (i,c)
    change pattern (rank a (finProdFinEquiv.symm (finProdFinEquiv (i,c))).1)
      (finProdFinEquiv.symm (finProdFinEquiv (i,c))).2 = _
    rw [ht]
  simp_rw [he]
  exact joint hd

def raw (s T D : ℕ) (a : Fin K) (x : ℕ) :=
  let L := span s (K*D) T
  letter s (run s T (x/L + D*a.val)) (x%L)

theorem pre_raw (a : Fin K) (x : Fin (D * span s (K*D) T)) :
    (pre a x).val = raw s T D a x.val := by
  unfold pre
  rw [formula]
  rfl

theorem raw_eq (a : Fin K) (d : Fin D) {x : ℕ} (hx : x < span s (K*D) T) :
    raw s T D a (span s (K*D) T * d.val + x) = letter s (run s T (rank a d).val) x := by
  let C := span s (K*D) T
  have hc : 0 < C := by change x < C at hx; omega
  obtain ⟨h1,h2⟩ := (Nat.div_mod_unique hc (a := C*d.val+x) (d := d.val) (c := x)).mpr
    ⟨add_comm _ _,hx⟩
  change letter s (run s T ((C*d.val+x)/C + D*a.val)) ((C*d.val+x)%C) = _
  rw [h1,h2]
  rfl

private theorem pieces (hs : 8 ≤ s) (ht : 0 < T) {a b : Fin K} {d e : Fin D}
    {x y m : ℕ} (hx : x+m < span s (K*D) T) (hy : y+m < span s (K*D) T)
    (hc : span s (K*D) T ≤ 2*(m+1))
    (he : ∀ l ≤ m, raw s T D a (span s (K*D) T * d.val + (x+l)) =
      raw s T D b (span s (K*D) T * e.val + (y+l))) : a = b ∧ d = e := by
  apply rank_inj
  by_contra hn
  apply disjoint hs ht hn x y m hc
  intro l hl
  rw [← raw_eq a d (by omega : x+l < span s (K*D) T),
    ← raw_eq b e (by omega : y+l < span s (K*D) T)]
  exact he l hl

private theorem crossing (hs : 8 ≤ s) (ht : 0 < T) (a : Fin K) (hD : 4 ≤ D)
    (b : ℕ) (hb : 0 < b) (hbc : b < span s (K*D) T)
    (h : ∀ l < b, raw s T D a (span s (K*D) T + l) =
      raw s T D a (span s (K*D) T - b + l)) : False := by
  let C := span s (K*D) T
  let i : Fin D := ⟨0,by omega⟩
  let j : Fin D := ⟨1,by omega⟩
  let r := run s T (rank a i).val
  let R := run s T (rank a j).val
  have hC : b < C := hbc
  have he (l : ℕ) (hl : l < b) : letter s r (C-b+l) = letter s R l := by
    rw [show letter s r (C-b+l) = raw s T D a (C*i.val+(C-b+l)) from
      (raw_eq a i (by change C-b+l < C; omega)).symm,
      show letter s R l = raw s T D a (C*j.val+l) from (raw_eq a j (by omega)).symm]
    simpa only [i,j,mul_zero,mul_one,zero_add,C] using (h l hl).symm
  have hlt : (rank a i).val < (rank a j).val := by
    simp only [rank,finProdFinEquiv_apply_val,i,j]; omega
  have hr : 0 < r := runs_pos (by omega) ht _
  have hg : s*s*r ≤ R := runs_grow (by omega) hlt
  by_cases hl : 4*r ≤ b-1
  · exact disjoint_runs hs hr hg (C-b) 0 (b-1) hl
      (fun l hl' => by rw [zero_add]; exact he l (by omega))
  · have hL := he (b-1) (by omega)
    rw [show C-b+(b-1) = C-1 by omega,last_digit hs ht (rank a i)] at hL
    have hh : b-1 < R := by
      have hh' : 4 ≤ s*s := by nlinarith
      exact lt_of_lt_of_le (by omega : b-1 < 4*r) ((Nat.mul_le_mul_right r hh').trans hg)
    rw [letter,Nat.div_eq_of_lt hh,Nat.zero_mod] at hL
    omega

/-- Coincidence with the first entire stripe already forces zero displacement
and equality of the two tags. In particular this proves the half-length test E3. -/
theorem recognisable (hs : 8 ≤ s) (ht : 0 < T) (hD : 4 ≤ D) (a b : Fin K)
    (u : ℕ) (hu : u + span s (K*D) T ≤ D * span s (K*D) T)
    (he : ∀ l < span s (K*D) T, raw s T D a (u+l) = raw s T D b l) :
    a = b ∧ u = 0 := by
  let C := span s (K*D) T
  have hc : 0 < C := Nat.mul_pos (pow_pos (by omega) _) ht
  change u+C ≤ D*C at hu
  have hx : u/C < D := (Nat.div_lt_iff_lt_mul hc).mpr (by omega)
  let i : Fin D := ⟨u/C,hx⟩
  let j : Fin D := ⟨0,by omega⟩
  let w := u%C
  have hw : w < C := Nat.mod_lt _ hc
  have hrep : u = C*i.val+w := (Nat.div_add_mod _ _).symm
  by_cases h : 2*w ≤ C
  · have h1 := pieces hs ht (a := a) (b := b) (d := i) (e := j)
      (x := w) (y := 0) (m := C-w-1) (by change _ < C;omega) (by change _ < C;omega)
      (by change C ≤ _;omega) (fun l hl => by
        rw [← add_assoc,← hrep,show j.val = 0 by rfl,mul_zero,zero_add,zero_add]
        exact he l (by change l < C; omega))
    obtain ⟨rfl,hi⟩ := h1
    rw [hi,show j.val = 0 by rfl,mul_zero,zero_add] at hrep
    refine ⟨rfl,?_⟩
    by_contra hn
    apply crossing hs ht a hD w (by omega) hw
    intro l hl
    have hz := he (C-w+l) (by change C-w+l < C; omega)
    rwa [show u + (C-w+l) = C+l by omega] at hz
  · have hlt : i.val+1 < D := by
      by_contra! hn
      have hh := Nat.mul_le_mul_left C hn
      rw [mul_add,mul_one] at hh
      rw [mul_comm D] at hu
      omega
    let p : Fin D := ⟨i.val+1,hlt⟩
    have h1 := pieces hs ht (a := a) (b := b) (d := p) (e := j)
      (x := 0) (y := C-w) (m := w-1) (by change _ < C;omega) (by change _ < C;omega)
      (by change C ≤ _;omega) (fun l hl => by
        change raw s T D a (C*(i.val+1)+(0+l)) = raw s T D b (C*0+(C-w+l))
        rw [mul_add,mul_one,mul_zero,zero_add,zero_add,
          show C*i.val+C+l = u+(C-w+l) by omega]
        exact he _ (by change _ < C;omega))
    have hh : i.val+1 = 0 := congrArg Fin.val h1.2
    omega

theorem no_overlap (hs : 8 ≤ s) (ht : 0 < T) (hD : 4 ≤ D) (a b : Fin K)
    {u length : ℕ} (hu : 0 < u) (hend : u+length ≤ D*span s (K*D) T)
    (hl : (D*span s (K*D) T)/2 ≤ length) :
    ∃ l < length, raw s T D a (u+l) ≠ raw s T D b l := by
  have hc : span s (K*D) T ≤ length := by
    have h := Nat.mul_le_mul_right (span s (K*D) T) hD
    omega
  by_contra! he
  exact hu.ne' (recognisable hs ht hD a b u (by omega) (fun l h => he l (by omega))).2

theorem pre_inj (hs : 8 ≤ s) (ht : 0 < T) (hD : 4 ≤ D) :
    Injective (pre (s := s) (T := T) (D := D) (K := K)) := by
  intro a b h
  have hd := Nat.le_mul_of_pos_left (span s (K*D) T) (by omega : 0 < D)
  refine (recognisable hs ht hD a b 0 (by omega) ?_).1
  intro l hl
  let i : Fin (D*span s (K*D) T) := ⟨l,hl.trans_le hd⟩
  have he := congrArg Fin.val (congrFun h i)
  rw [pre_raw,pre_raw] at he
  rw [zero_add]
  exact he

end ToralAbC.Symbolic.Feldman
