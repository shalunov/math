import DGNames
namespace ToralAbC.Twist
private def offsetRaw (M d : Nat) : Nat :=
  if d < 2*M then (if d % 2 = 0 then 0 else (d+1)/2)
  else (if d % 2 = 0 then d/2+1 else 1)
private theorem offsetRawSum (M d : Nat) (hd : d < 4*M) :
  offsetRaw M d + offsetRaw M (4*M-1-d) = 1 ∨
  offsetRaw M d + offsetRaw M (4*M-1-d) = 2*M+1 := by
  unfold offsetRaw
  repeat' first | split | omega
theorem actual_offset_sum (n q d : Nat) (hd : d < blocks n q) :
  (offset n q d + offset n q (blocks n q-1-d)) % q = 1 % q := by
  have hB : blocks n q = 4*(2^n*q) := by
    unfold blocks
    rw [Nat.pow_add]
    change (2^n * 4) * q = 4*(2^n*q)
    ac_rfl
  have hM : 2^(n+1)*q = 2*(2^n*q) := by
    rw [Nat.pow_succ]
    ac_rfl
  have hk (i : Nat) : offset n q i % q = offsetRaw (2^n*q) i % q := by
    simp only [offset, offsetRaw, hM]
    repeat' first | split | simp_all
  rw [Nat.add_mod, hk, hk, ← Nat.add_mod, hB] 
  rcases offsetRawSum (2^n*q) d (by rwa [hB] at hd) with h|h
  · rw [h]
  · rw [h, Nat.add_mod]
    rw [show 2*(2^n*q) = (2*2^n)*q by ac_rfl, Nat.mul_mod_left]
    simp

end ToralAbC.Twist
namespace ToralAbC.Symbolic.Decoration
theorem residue_pair_from_actual_specs (p q oi oj m r s : Nat)
    (hp : 0 < q) (hm : m < q) (hc : Nat.Coprime p q)
    (hr : r < q) (hs : s < q)
    (ho : oi+oj ≡ 1 [MOD q])
    (hf : p*r ≡ oi+m [MOD q])
    (hg : p*s ≡ oj+(q-1-m) [MOD q]) :
    (r = 0 ∧ s = 0) ∨ r+s = q := by
  have hh := hf.add hg
  rw [← Nat.mul_add p r s] at hh
  have hright : 1 + (m + (q-1-m)) = q := by omega
  have hadd := ho.add (Nat.ModEq.refl (m+(q-1-m)) : m+(q-1-m) ≡ m+(q-1-m) [MOD q])
  rw [hright] at hadd
  have hw : p*(r+s) ≡ p*0 [MOD q] := by
    simp only [mul_zero]
    exact (hh.trans (by simpa only [add_assoc,add_left_comm,add_comm] using hadd)).trans
      (by simp [Nat.ModEq])
  have hz := Nat.ModEq.cancel_left_of_coprime hc.symm hw
  have hmod : (r+s) % q = 0 := by simpa [Nat.ModEq] using hz
  by_cases hx : r+s < q
  · rw [Nat.mod_eq_of_lt hx] at hmod
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt hx), Nat.mod_eq_of_lt (by omega : r+s-q < q)] at hmod
    omega

private theorem repeat_read {α : Type} (w : List α) (hw : 0 < w.length)
    (n p : Nat) (hp : p < (repeatWord n w).length) :
    (repeatWord n w)[p] = w[p % w.length]'(Nat.mod_lt _ hw) := by
  induction n generalizing p with
  | zero => simp [repeatWord] at hp
  | succ n ih =>
    have he : repeatWord (n+1) w = w ++ repeatWord n w := rfl
    by_cases h : p < w.length
    · simp only [he, List.getElem_append_left h, Nat.mod_eq_of_lt h]
    · have h' : w.length ≤ p := Nat.le_of_not_gt h
      have hk : p-w.length < (repeatWord n w).length := by
        rw [he,List.length_append] at hp
        omega
      simp only [he, List.getElem_append_right h', ih _ hk]
      congr 1
      exact (Nat.mod_eq_sub_mod h').symm

theorem seam_interior {α : Type} (w : List α) (l p : Nat) (b e : α)
    (h₁ : w.length ≤ p) (h₂ : p < (repeatWord (l-1) w).length) :
    ((repeatWord (l-1) w) ++ List.replicate w.length b)[p]'(by simp; omega) =
      (List.replicate w.length e ++ repeatWord (l-1) w)[p]'(by simp; omega) := by
  have hw : 0 < w.length := by
    by_cases h : w.length = 0
    · rw [repeat_length,h,Nat.mul_zero] at h₂
      omega
    · omega
  have hn : (List.replicate w.length e).length ≤ p := by simpa using h₁
  have hq : p-w.length < (repeatWord (l-1) w).length := by omega
  rw [List.getElem_append_left h₂, List.getElem_append_right hn]
  simp only [List.length_replicate]
  rw [repeat_read w hw (l-1) p h₂, repeat_read w hw (l-1) (p-w.length) hq]
  congr 1
  exact Nat.mod_eq_sub_mod h₁
theorem reverse_repeatWord {α : Type} (n : Nat) (w : List α) :
    (repeatWord n w).reverse = repeatWord n w.reverse := by
  simp [repeatWord,List.reverse_flatten]

theorem actual_residue_pair (n : Nat) (a : Angle) (m d : Nat)
    (hm : m < a.q) (hd : d < Twist.blocks n a.q) :
    let r := residue n a m d
    let s := residue n a (a.q-1-m) (Twist.blocks n a.q-1-d)
    (r = 0 ∧ s = 0) ∨ r+s = a.q :=
  residue_pair_from_actual_specs a.p a.q _ _ m _ _ a.pos hm a.reduced
    (Nat.mod_lt _ a.pos) (Nat.mod_lt _ a.pos)
    (Twist.actual_offset_sum n a.q d hd) (residue_spec n a m d)
    (residue_spec n a (a.q-1-m) (Twist.blocks n a.q-1-d))

def swappedBlock (n : Nat) (a : Angle) (l m d : Nat) (w : List Letter) : List Letter :=
  List.replicate (a.q - residue n a m d) endMark ++
    (repeatWord (l-1) w ++ List.replicate (residue n a m d) beginMark)

theorem actual_nonseam_block (n : Nat) (a : Angle) (l m d : Nat) (w : List Letter)
    (hm : m < a.q) (hd : d < Twist.blocks n a.q) (h0 : residue n a m d ≠ 0) :
    (block n a l m d w).reverse =
      swappedBlock n a l (a.q-1-m) (Twist.blocks n a.q-1-d) w.reverse := by
  rcases actual_residue_pair n a m d hm hd with hs|hs
  · exact False.elim (h0 hs.1)
  have hleft : a.q-residue n a (a.q-1-m) (Twist.blocks n a.q-1-d) = residue n a m d := by omega
  have hright : a.q-residue n a m d = residue n a (a.q-1-m) (Twist.blocks n a.q-1-d) := by omega
  simp only [block,swappedBlock,List.reverse_append,List.reverse_replicate,reverse_repeatWord,hleft,hright,List.append_assoc]

theorem actual_seam_words (n : Nat) (a : Angle) (l m d : Nat) (w : List Letter)
    (hm : m < a.q) (hd : d < Twist.blocks n a.q) (h0 : residue n a m d = 0) :
    (block n a l m d w).reverse =
      repeatWord (l-1) w.reverse ++ List.replicate a.q beginMark ∧
    swappedBlock n a l (a.q-1-m) (Twist.blocks n a.q-1-d) w.reverse =
      List.replicate a.q endMark ++ repeatWord (l-1) w.reverse := by
  have hs : residue n a (a.q-1-m) (Twist.blocks n a.q-1-d) = 0 := by
    rcases actual_residue_pair n a m d hm hd with he|he
    · exact he.2
    · have hh : residue n a (a.q-1-m) (Twist.blocks n a.q-1-d) < a.q := Nat.mod_lt _ a.pos
      omega
  simp [block,swappedBlock,h0,hs,reverse_repeatWord]

theorem actual_seam_interior (n : Nat) (a : Angle) (l m d p : Nat) (w : List Letter)
    (hm : m < a.q) (hd : d < Twist.blocks n a.q) (h0 : residue n a m d = 0)
    (hw : w.length = a.q) (h₁ : a.q ≤ p) (h₂ : p < (repeatWord (l-1) w.reverse).length) :
    ((block n a l m d w).reverse)[p]? =
      (swappedBlock n a l (a.q-1-m) (Twist.blocks n a.q-1-d) w.reverse)[p]? := by
  obtain ⟨hL,hR⟩ := actual_seam_words n a l m d w hm hd h0
  rw [hL,hR]
  have hq : w.reverse.length = a.q := by simpa using hw
  have he := seam_interior w.reverse l p beginMark endMark (by rwa [hq]) h₂
  have hA : p < (repeatWord (l-1) w.reverse ++ List.replicate w.reverse.length beginMark).length := by
    simp only [List.length_append,List.length_replicate]
    omega
  have hB : p < (List.replicate w.reverse.length endMark ++ repeatWord (l-1) w.reverse).length := by
    simp only [List.length_append,List.length_replicate]
    omega
  have he' : (repeatWord (l-1) w.reverse ++ List.replicate w.reverse.length beginMark)[p]? =
      (List.replicate w.reverse.length endMark ++ repeatWord (l-1) w.reverse)[p]? := by
    rw [List.getElem?_eq_getElem hA,List.getElem?_eq_getElem hB,he]
  simpa only [hq] using he'
end ToralAbC.Symbolic.Decoration
