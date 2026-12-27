import DGNativeFrameRead
import DGNativeClockResidue
import DDTriple
import DGLinks
namespace ToralAbC.Nested.DualGauge
open Symbolic Decoration
open Descent.Shift

private theorem cyclic_rotate_nat (w : List Letter) (hw : 0 < w.length) (i k : Nat) :
    cyclic (w.rotate i) k = cyclic w (↑(k+i) : ℤ) := by
  simp only [cyclic,List.length_rotate,← Int.natCast_mod,Int.toNat_natCast]
  rw [List.getElem?_rotate (Nat.mod_lt _ hw),Nat.mod_add_mod]

private theorem cyclic_nat_congr (w : List Letter) {i j : Nat}
    (h : i%w.length=j%w.length) : cyclic w i = cyclic w j := by
  simp only [cyclic,← Int.natCast_mod,Int.toNat_natCast,h]

theorem actual_residue_periodic (n : Nat) (a : Angle) (c : Nat) (hc : 0 < c) (i k : Nat) :
    let K := Twist.blocks n a.q
    let Q := a.q*K*c
    let j := i+Q*k
    residue n a ((j/c)/K) ((j/c)%K) = residue n a ((i/c)/K) ((i/c)%K) := by
  let K := Twist.blocks n a.q
  let Q := a.q*K*c
  let j := i+Q*k
  change residue n a ((j/c)/K) ((j/c)%K) = residue n a ((i/c)/K) ((i/c)%K)
  have hK : 0 < K := by unfold K Twist.blocks; exact Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
  have hj : j/c = i/c + K*(a.q*k) := by
    have hq : j=i+c*(K*(a.q*k)) := by dsimp [j,Q]; ring
    rw [hq,Nat.add_mul_div_left _ _ hc]
  rw [hj, Nat.add_mul_div_left _ _ hK]
  have he : (i/c+K*(a.q*k))%K=i/c%K := by
    rw [Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  rw [he]
  have hA := residue_spec n a (i/c/K + a.q*k) (i/c%K)
  have hB := residue_spec n a (i/c/K) (i/c%K)
  have hR : Twist.offset n a.q (i/c%K) + (i/c/K + a.q*k) ≡
      Twist.offset n a.q (i/c%K) + i/c/K [MOD a.q] := by
    unfold Nat.ModEq
    rw [← Nat.add_assoc, Nat.add_mod (Twist.offset n a.q (i/c%K) + i/c/K),Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod]
  have h := Nat.ModEq.cancel_left_of_coprime a.reduced.symm (hA.trans (hR.trans hB.symm))
  unfold Nat.ModEq at h
  simpa only [residue,Nat.mod_mod] using h

theorem actual_residue_mod (n : Nat) (a : Angle) (c : Nat) (hc : 0 < c) (i : Nat) :
    let K := Twist.blocks n a.q
    let Q := a.q*K*c
    let j := i%Q
    residue n a ((j/c)/K) ((j/c)%K) = residue n a ((i/c)/K) ((i/c)%K) := by
  let K := Twist.blocks n a.q
  let Q := a.q*K*c
  have h := actual_residue_periodic n a c hc (i%Q) (i/Q)
  dsimp only at h ⊢
  change residue n a (((i%Q + Q*(i/Q))/c)/K) (((i%Q + Q*(i/Q))/c)%K) = _ at h
  rw [Nat.mod_add_div] at h
  exact h.symm
private theorem actual_sized_frame_at (T : Trees) (e : Tolerances) (n : Nat)
    (j : Variable.Row T (n+1)) (x : Tape Letter) (A : ℤ)
    (h : occurs x A (twisted T e (n+1) j))
    (i : Nat)
    (hi : i < (angleAt T e n).q * Twist.blocks n (angleAt T e n).q * (actual T e n).c.val) :
    let a := angleAt T e n
    let c := (actual T e n).c.val
    let K := Twist.blocks n a.q
    let l := copies T e n
    ∃ w : List Letter, w.length = a.q ∧ w ≠ [] ∧ terminalBase w ∧
      occurs x (A + (i:ℤ)*(l*a.q)) (block n a l ((i/c)/K) ((i/c)%K) w) := by
  let a := angleAt T e n
  let c := (actual T e n).c.val
  let l := copies T e n
  let K := Twist.blocks n a.q
  have hc : 0 < c := (actual T e n).c.property
  have hK : 0 < K := by unfold K Twist.blocks; exact Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
  have hm : i/c/K<a.q := by
    apply (Nat.div_lt_iff_lt_mul hK).mpr
    exact (Nat.div_lt_iff_lt_mul hc).mpr hi
  let m : Fin a.q := ⟨i/c/K,hm⟩
  let d : Fin K := ⟨i/c%K,Nat.mod_lt _ hK⟩
  let u : Fin c := ⟨i%c,Nat.mod_lt _ hc⟩
  let w := twisted T e n (fromSite T e n j (finProdFinEquiv (d,u)))
  have he : m.val*(K*c)+d.val*c+u.val=i := by
    calc
      _ = ((i/c)%K+K*(i/c/K))*c+i%c := by dsimp [m,d,u]; ring
      _ = i := by
        rw [Nat.mod_add_div, Nat.mul_comm (i/c) c, Nat.add_comm]
        exact Nat.mod_add_div i c
  have h₀ : w ≠ [] := by
    intro he
    have hh := size_twisted T e n (fromSite T e n j (finProdFinEquiv (d,u)))
    change w.length = a.q at hh
    rw [he,List.length_nil] at hh
    exact a.pos.ne' hh.symm
  exact ⟨w, size_twisted T e n _, h₀, (twisted_markers T e n _).1, by
    have ht := actual_frame_occurs T e n j x A h m d u
    dsimp only at ht ⊢
    rwa [he] at ht⟩

theorem twisted_rotation_rigid (T : Trees) (e : Tolerances) (n : Nat)
    (hq : 2 ≤ (angleAt T e n).q) (j k : Variable.Row T (n+1)) (off : Nat)
    (hoff : off < (twisted T e (n+1) j).length)
    (h : (twisted T e (n+1) j).rotate off = twisted T e (n+1) k) :
    off=0 ∧ j=k := by
  let a := angleAt T e n
  let c := (actual T e n).c.val
  let l := copies T e n
  let K := Twist.blocks n a.q
  let Q := a.q*K*c
  let F := l*a.q
  let w := twisted T e (n+1) j
  let v := twisted T e (n+1) k
  have hl : 2 ≤ l := at_least_two T e n
  have hc : 0 < c := (actual T e n).c.property
  have hK : 0 < K := by unfold K Twist.blocks; exact Nat.mul_pos (Nat.pow_pos (by decide)) a.pos
  have hQ : 0 < Q := Nat.mul_pos (Nat.mul_pos a.pos hK) hc
  have hlen : w.length = Q*F := by
    unfold w
    rw [expansion]
    have hh := twist_length (n := n) (a := a) (c := c) (l := l) (w := (blocksAt T e n j).w)
      hl (fun z => size_twisted T e n _)
    exact hh.trans (by dsimp [Q,F,K]; ring)
  have hw : 0 < w.length := by rw [hlen]; exact Nat.mul_pos hQ (Nat.mul_pos (by omega) a.pos)
  have hF : 0 < F := Nat.mul_pos (by omega) a.pos
  obtain ⟨d,hd⟩ := twisted_rotated_frame_grid T e n j k off hoff h
  change off=F*d at hd
  let R (i : Nat) := residue n a ((i/c)/K) ((i/c)%K)
  have hmod (i : Nat) : R (i%Q) = R i := actual_residue_mod n a c hc i
  have hres (i : Nat) (hi : i<Q) : R i = R (i+d) := by
    let u := (i+d)%Q
    have hu : u<Q := Nat.mod_lt _ hQ
    have h0 : occurs (cyclic w) 0 w := (Paired.cyclic_triple (q := w.length) rfl).2.1
    have h1 : occurs (cyclic v) 0 v := (Paired.cyclic_triple (q := v.length) rfl).2.1
    obtain ⟨U,hUL,hUne,hUterminal,hU⟩ := actual_sized_frame_at T e n j (cyclic w) 0 h0 u hu
    obtain ⟨V,hVL,hVne,hVterminal,hV⟩ := actual_sized_frame_at T e n k (cyclic v) 0 h1 i hi
    let bu := block n a l ((u/c)/K) ((u/c)%K) U
    let bv := block n a l ((i/c)/K) ((i/c)%K) V
    have hbU : bu.length=F := block_length n a hl _ _ hUL
    have hbV : bv.length=F := block_length n a hl _ _ hVL
    have hb : bu = bv := by
      apply List.ext_getElem?
      intro z
      by_cases hz : z<F
      · have hhU := hU z (by rwa [hbU])
        have hhV := hV z (by rwa [hbV])
        change bu[z]? = some (cyclic w (0+(u:ℤ)*((l:ℤ)*a.q)+z)) at hhU
        change bv[z]? = some (cyclic v (0+(i:ℤ)*((l:ℤ)*a.q)+z)) at hhV
        have huC : (↑(u*F+z) : ℤ) = 0+(u:ℤ)*((l:ℤ)*a.q)+z := by dsimp [F]; ring
        have hiC : (↑(i*F+z) : ℤ) = 0+(i:ℤ)*((l:ℤ)*a.q)+z := by dsimp [F]; ring
        rw [← huC] at hhU
        rw [← hiC] at hhV
        have hrot : w.rotate off = v := h
        rw [hhU,hhV,← hrot]
        rw [cyclic_rotate_nat w hw off]
        congr 1
        apply cyclic_nat_congr
        rw [hlen,hd,show i*F+z+F*d=(i+d)*F+z by ring]
        rw [Nat.add_mod (u*F) z, Nat.add_mod ((i+d)*F) z, Nat.mul_mod_mul_right,Nat.mul_mod_mul_right]
        rw [Nat.mod_eq_of_lt hu]
      · rw [List.getElem?_eq_none (by rw [hbU]; omega : bu.length ≤ z),
          List.getElem?_eq_none (by rw [hbV]; omega : bv.length ≤ z)]
    have hUread := actual_frame_last n a l ((u/c)/K) ((u/c)%K) U hl hUne hUterminal
    have hVread := actual_frame_last n a l ((i/c)/K) ((i/c)%K) V hl hVne hVterminal
    change NativeMarkers.run isEnd bu.reverse = R u at hUread
    change NativeMarkers.run isEnd bv.reverse = R i at hVread
    rw [hb,hVread] at hUread
    exact hUread.trans (hmod _)
  have hR (i : Nat) : R i = R (i+d) := by
    have hm := hres (i%Q) (Nat.mod_lt _ hQ)
    rw [hmod] at hm
    calc
      R i = R (i%Q+d) := hm
      _ = R ((i%Q+d)%Q) := (hmod _).symm
      _ = R ((i+d)%Q) := by rw [Nat.mod_add_mod]
      _ = R (i+d) := hmod _
  have hdvd := NativeClock.twist_residue_primitive n a c d hq hc hR
  have hK' : K=4*(2^n*a.q) := by
    unfold K Twist.blocks
    rw [Nat.pow_add]
    change (2^n * 4)*a.q = 4*(2^n*a.q)
    ac_rfl
  have hD : Q ∣ d := by
    convert hdvd using 1
    dsimp [Q]
    rw [hK']
    ac_rfl
  have hbound : d<Q := by
    rw [hlen,hd, Nat.mul_comm Q F] at hoff
    exact (Nat.mul_lt_mul_left hF).mp hoff
  have hz := Nat.eq_zero_of_dvd_of_lt hD hbound
  have hoff0 : off=0 := by simp [hd,hz]
  refine ⟨hoff0,lookup T e (n+1) ?_⟩
  simpa [hoff0] using h
end ToralAbC.Nested.DualGauge
