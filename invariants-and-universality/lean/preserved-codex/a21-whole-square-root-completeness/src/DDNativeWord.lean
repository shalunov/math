import DDNativeTime

namespace ToralAbC.Nested.Descent.Shift.Paired.Native

variable {α : Type}

def repeatRaw (n : Nat) (w : List α) : List α := (List.replicate n w).flatten

theorem repeatRaw_length (n : Nat) (w : List α) :
    (repeatRaw n w).length = n*w.length := by
  induction n with
  | zero => simp [repeatRaw]
  | succ n ih =>
    rw [repeatRaw,List.replicate_succ,List.flatten_cons,List.length_append,Nat.succ_mul]
    rw [show (List.replicate n w).flatten = repeatRaw n w from rfl,ih]
    omega

theorem get_repeatRaw (w : List α) (n i : Nat) (h : i < n*w.length) :
    (repeatRaw n w)[i]? = w[i % w.length]? := by
  induction n generalizing i with
  | zero => simp at h
  | succ n ih =>
    rw [repeatRaw,List.replicate_succ,List.flatten_cons]
    by_cases hi : i < w.length
    · rw [List.getElem?_append_left hi, Nat.mod_eq_of_lt hi]
    · have hle : w.length ≤ i := by omega
      have hs : i - w.length < n*w.length := by rw [Nat.succ_mul] at h; omega
      rw [List.getElem?_append_right hle,Nat.mod_eq_sub_mod hle]
      exact ih (i-w.length) hs

/-- Read a radius-q window in the copy indexed k; it sees the same old cyclic
phase even when the window wraps that old word's end. -/
theorem get_sheltered {w : List α} (b e : α) {L k q r s : Nat}
    (hw : w.length = q) (hk : 2 ≤ k) (hk' : k + 3 ≤ L)
    (hr : r < q) (hs : s < q) {t : Int} (ht : -(q : Int) ≤ t) (ht' : t ≤ q) :
    (List.replicate (q-s) b ++
      (repeatRaw (L-1) w ++ List.replicate s e))[( (k:Int)*q + r + t ).toNat]? =
      w[((r : Int) + s + t) % q |>.toNat]? := by
  let p : Int := (k : Int)*q+r+t
  let a : Int := p-(q-(s:Int))
  have ha : 0 ≤ a ∧ a < ((L:Int)-1)*q := inside_repeat hk hk' hr hs ht ht'
  have hp : 0 ≤ p := by
    dsimp [a] at ha
    omega
  have hpre : q-s ≤ p.toNat := by
    dsimp [a] at ha
    omega
  have haq : p.toNat-(q-s) = a.toNat := by
    dsimp [a]
    omega
  have hn : a.toNat < (L-1)*q := by
    have hL : 1 ≤ L := by omega
    have hh : ((L-1:Nat):Int) = (L:Int)-1 := by omega
    have hs : (a.toNat:Int) < (((L-1)*q:Nat):Int) := by
      rw [Int.toNat_of_nonneg ha.1,Int.natCast_mul,hh]
      exact ha.2
    exact_mod_cast hs
  change (List.replicate (q-s) b ++
      (repeatRaw (L-1) w ++ List.replicate s e))[p.toNat]? = _
  rw [List.getElem?_append_right (by simpa only [List.length_replicate] using hpre)]
  rw [List.length_replicate,haq]
  rw [List.getElem?_append_left (by rw [repeatRaw_length,hw]; exact hn)]
  rw [get_repeatRaw _ _ _ (by rwa [hw]), hw]
  have hmod : a.toNat % q = (((r : Int) + s + t) % q).toNat := by
    calc
      a.toNat % q = (a % (q : Int)).toNat := by
        simpa only [Int.toNat_natCast] using
          (Int.toNat_emod ha.1 (Int.natCast_nonneg q)).symm
      _ = (((r : Int) + s + t) % q).toNat := by
        dsimp only [a,p]
        rw [repeat_phase]
  rw [hmod]

#print axioms get_sheltered
end ToralAbC.Nested.Descent.Shift.Paired.Native
