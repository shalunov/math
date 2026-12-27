import Lean.Elab.Tactic.Omega
namespace ToralAbC.NativeClock
def low (M i : Nat) : Prop := i % (2*M) < M-1

theorem low_edge (M i : Nat) (hM : 2 ≤ M) :
  (low M i ∧ ¬ low M (i+1)) ↔ i % (2*M) = M-2 := by
  have hp : 0 < 2*M := by omega
  have hi := Nat.mod_lt i hp
  have hmod : (i+1) % (2*M) = ((i%(2*M))+1)%(2*M) := by
    rw [Nat.add_mod i 1 (2*M)]
    rw [Nat.mod_eq_of_lt (show 1 < 2*M by omega)]
  unfold low
  rw [hmod]
  constructor
  · intro h
    rw [Nat.mod_eq_of_lt (show i%(2*M)+1 < 2*M by omega)] at h
    omega
  · intro h
    rw [Nat.mod_eq_of_lt (show i%(2*M)+1 < 2*M by omega)]
    omega

theorem shift_low (M k : Nat) (hM : 2 ≤ M)
    (h : ∀ i, low M i ↔ low M (i+k)) : k % (2*M) = 0 := by
  have h0 : (M-2)%(2*M) = M-2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨h1,h2⟩ := (low_edge M (M-2) hM).mpr h0
  have h3 := (low_edge M (M-2+k) hM).mp
    ⟨(h (M-2)).mp h1, fun h' => h2 ((h (M-2+1)).mpr (by
      rwa [show M-2+1+k = M-2+k+1 by omega]))⟩
  rw [Nat.add_mod, h0] at h3
  have hk := Nat.mod_lt k (show 0 < 2*M by omega)
  by_cases ht : M-2+k%(2*M) < 2*M
  · rw [Nat.mod_eq_of_lt ht] at h3
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt ht),
      Nat.mod_eq_of_lt (show M-2+k%(2*M)-2*M < 2*M by omega)] at h3
    omega
def raw (M d : Nat) : Nat :=
  if d < 2*M then (if d % 2 = 0 then 0 else (d+1)/2)
  else (if d % 2 = 0 then d/2+1 else 1)
def clock (M q i : Nat) : Nat := (i / (4*M) + raw M (i % (4*M))) % q
def evenRaw (M i : Nat) : Nat :=
  i/(2*M) + if i%(2*M) < M then 0 else i%(2*M)+1
theorem clock_even (M q i : Nat) :
    clock M q (2*i) = evenRaw M i % q := by
  have he : 4*M = 2*(2*M) := by omega
  have hdiv : 2*i / (2*(2*M)) = i / (2*M) := by
    exact Nat.mul_div_mul_left _ _ (by decide)
  unfold clock
  rw [he,hdiv,Nat.mul_mod_mul_left]
  unfold raw evenRaw
  have hb : 2*(i%(2*M)) < 2*M ↔ i%(2*M) < M := by omega
  have hc : 2*(i%(2*M)) % 2 = 0 := by omega
  have hd : (2*(i%(2*M)))/2 = i%(2*M) := by omega
  simp only [hb,hc,hd, ↓reduceIte]

theorem add_one_not_eq (q x : Nat) (hq : 2 ≤ q) : (x+1)%q ≠ x%q := by
  rw [Nat.add_mod x 1 q, Nat.mod_eq_of_lt (show 1 < q by omega)]
  have hx := Nat.mod_lt x (show 0 < q by omega)
  by_cases h : x%q+1 < q
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),
      Nat.mod_eq_of_lt (show x%q+1-q < q by omega)]
    omega

theorem even_ge (M q i : Nat) (hq : 2 ≤ q) (hM : 2 ≤ M) (hdvd : q ∣ M) :
    (evenRaw M (i+1) % q = evenRaw M i % q) ↔ low M i := by
  have hP : 0 < 2*M := by omega
  have hi := Nat.mod_lt i hP
  have hmod : (i+1) % (2*M) = ((i%(2*M))+1)%(2*M) := by
    rw [Nat.add_mod i 1 (2*M), Nat.mod_eq_of_lt (show 1 < 2*M by omega)]
  have hdiv : (i+1)/(2*M) = i/(2*M)+(if 2*M ≤ i%(2*M)+1 then 1 else 0) := by
    rw [Nat.add_div hP,Nat.div_eq_of_lt (show 1 < 2*M by omega),
      Nat.mod_eq_of_lt (show 1 < 2*M by omega),Nat.add_zero]
  unfold evenRaw low
  rw [hdiv,hmod]
  by_cases hw : 2*M ≤ i%(2*M)+1
  · have hh : i%(2*M)+1=2*M := by omega
    rw [ite_eq_left hw,hh,Nat.mod_self,ite_eq_left (by omega),ite_eq_right (by omega)]
    rw [Nat.add_zero]
    have hd : (2*M)%q=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hdvd 2)
    rw [Nat.add_mod (i/(2*M)) (2*M) q,hd]
    simp only [Nat.add_zero,Nat.mod_mod]
    have ha := add_one_not_eq q (i/(2*M)) hq
    exact ⟨fun e => False.elim (ha e),fun hc => False.elim (by omega)⟩
  · have hnowrap : i%(2*M)+1 < 2*M := Nat.lt_of_not_ge hw
    rw [ite_eq_right hw,Nat.mod_eq_of_lt hnowrap,Nat.add_zero]
    by_cases h₁ : i%(2*M)+1 < M
    · rw [ite_eq_left h₁,ite_eq_left (by omega)]
      exact ⟨fun _ => by omega,fun _ => rfl⟩
    · rw [ite_eq_right h₁]
      by_cases h₂ : i%(2*M) < M
      · have he : i%(2*M)+2=M+1 := by omega
        rw [ite_eq_left h₂,Nat.add_zero,he]
        have hd : (M+1)%q = 1 := by
          rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdvd,Nat.zero_add,
            Nat.mod_mod,Nat.mod_eq_of_lt (by omega : 1 < q)]
        rw [Nat.add_mod (i/(2*M)) (M+1) q,hd]
        have ha := add_one_not_eq q (i/(2*M)) hq
        rw [Nat.add_mod (i/(2*M)) 1 q, Nat.mod_eq_of_lt (show 1 < q by omega)] at ha
        exact ⟨fun e => False.elim (ha e),fun hc => False.elim (by omega)⟩
      · rw [ite_eq_right h₂,
          show i/(2*M)+(i%(2*M)+1+1) = (i/(2*M)+(i%(2*M)+1))+1 by omega]
        have ha := add_one_not_eq q (i/(2*M)+(i%(2*M)+1)) hq
        exact ⟨fun e => False.elim (ha e),fun hc => False.elim (by omega)⟩
theorem even_period (M q k : Nat) (hq : 2 ≤ q) (hM : 2 ≤ M) (hdvd : q ∣ M)
    (h : ∀ i, clock M q (2*i) = clock M q (2*(i+k))) : (2*M) ∣ k := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  apply shift_low M k hM
  intro i
  rw [← even_ge M q i hq hM hdvd, ← even_ge M q (i+k) hq hM hdvd]
  simp only [← clock_even]
  rw [h i, h (i+1), show i+1+k = i+k+1 by omega]

theorem clock_primitive (M q d : Nat) (hq : 2 ≤ q) (hM : 2 ≤ M) (hdvd : q ∣ M)
    (h : ∀ i, clock M q i = clock M q (i+d)) : (4*M*q) ∣ d := by
  have hs : (2*M) ∣ d := by
    apply even_period M q d hq hM hdvd
    intro i
    rw [show 2*(i+d) = 2*i+d+d by omega]
    exact (h (2*i)).trans (h (2*i+d))
  obtain ⟨j,hj⟩ := hs
  let k := M*j
  have hk : d=2*k := by simpa [k,Nat.mul_assoc] using hj
  have hsmall : (2*M) ∣ k := by
    apply even_period M q k hq hM hdvd
    intro i
    rw [Nat.mul_add,← hk]
    exact h (2*i)
  obtain ⟨v,hv⟩ := hsmall
  have hd : d=(4*M)*v := by
    rw [hk,hv,← Nat.mul_assoc]
    congr 1
    omega
  have hp : 0 < 4*M := by omega
  have hE := h 0
  rw [Nat.zero_add,hd] at hE
  unfold clock raw at hE
  rw [Nat.mul_mod_right,Nat.mul_div_cancel_left _ hp] at hE
  simp only [Nat.zero_div,Nat.zero_mod] at hE
  simp only [ite_eq_left (show 0 < 2*M by omega), ↓reduceIte, Nat.add_zero] at hE
  obtain ⟨b,hb⟩ := Nat.dvd_iff_mod_eq_zero.mpr hE.symm
  exact ⟨b,by rw [hd,hb]; ac_rfl⟩
theorem repeat_clock_primitive (M q c d : Nat) (hq : 2 ≤ q) (hM : 2 ≤ M)
    (hdvd : q ∣ M) (hc : 0 < c)
    (h : ∀ i, clock M q (i/c) = clock M q ((i+d)/c)) : (4*M*q*c) ∣ d := by
  have hz : clock M q 0 = 0 := by
    simp [clock,raw, show 0 < 2*M by omega]
  have ho : clock M q 1 = 1 := by
    simp [clock,raw,Nat.div_eq_of_lt (show 1 < 4*M by omega),
      Nat.mod_eq_of_lt (show 1 < 4*M by omega),
      Nat.mod_eq_of_lt (show 1 < q by omega)]
  have kth : (c-1)/c=0 := Nat.div_eq_of_lt (by omega)
  have cth : c/c=1 := Nat.div_self hc
  have ha := h (c-1)
  have hb := h c
  rw [kth,hz] at ha
  rw [cth,ho] at hb
  have hdiv : (c+d)/c = d/c+1 := by
    rw [Nat.add_comm, Nat.add_div hc, cth, Nat.mod_self]
    simp only [Nat.add_zero,
      ite_eq_right (Nat.not_le_of_lt (Nat.mod_lt _ hc))]
  have hd0 : d%c=0 := by
    by_cases hx : d%c=0
    · exact hx
    · have hp : c ≤ d%c+(c-1)%c := by
        rw [Nat.mod_eq_of_lt (show c-1<c by omega)]
        omega
      have he : (c-1+d)/c = (c+d)/c := by
        rw [Nat.add_comm (c-1), Nat.add_div hc, hdiv, kth, ite_eq_left hp, Nat.add_zero]
      rw [he,← hb] at ha
      omega
  obtain ⟨j,hj⟩ := Nat.dvd_iff_mod_eq_zero.mpr hd0
  have hnorm : ∀ i, clock M q i = clock M q (i+j) := by
    intro i
    have ht := h (c*i)
    rw [Nat.mul_div_cancel_left _ hc,hj,← Nat.mul_add,Nat.mul_div_cancel_left _ hc] at ht
    exact ht
  obtain ⟨b,hb'⟩ := clock_primitive M q j hq hM hdvd hnorm
  exact ⟨b,by rw [hj,hb']; ac_rfl⟩
end ToralAbC.NativeClock
