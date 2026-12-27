import DGNativeMarkers
namespace ToralAbC.Nested.DualGauge
open Symbolic Decoration
open ToralAbC.NativeMarkers (run bounded lastBreak)

private theorem cat_dvd_grid {k H F : Nat} (hH : 0 < H) (f : Fin k → List Letter)
    (hsize : ∀ j, F ∣ (f j).length)
    (hend : ∀ j, lastBreak isBegin (f j))
    (hlocal : ∀ j i, run isBegin ((f j).drop i) = H → F ∣ i)
    (i : Nat) (hi : run isBegin ((cat f).drop i) = H) : F ∣ i := by
  induction k generalizing i with
  | zero => simp [cat,run] at hi; omega
  | succ k ih =>
    let w := f 0
    let v := cat (fun j : Fin k => f j.succ)
    have hs : cat f = w ++ v := by
      unfold cat w v
      rw [List.ofFn_succ,List.flatten_cons]
      rfl
    have he : lastBreak isBegin w := hend 0
    rw [hs] at hi
    by_cases ht : i < w.length
    · have hd : lastBreak isBegin (w.drop i) := by
        intro a ha
        rw [List.getLast?_drop,ite_eq_right (Nat.not_le_of_lt ht)] at ha
        exact he _ ha
      have hn : w.drop i ≠ [] := fun hh => (Nat.not_le_of_lt ht) (List.drop_eq_nil_iff.mp hh)
      rw [List.drop_append_of_le_length (Nat.le_of_lt ht),
        NativeMarkers.run_append _ _ _ (NativeMarkers.run_lt_of_lastBreak _ _ hd hn)] at hi
      exact hlocal 0 i hi
    · have hh : w.length ≤ i := Nat.le_of_not_gt ht
      rw [List.drop_append,List.drop_eq_nil_iff.mpr hh,List.nil_append] at hi
      have hD := ih (fun j => f j.succ)
        (fun j => hsize j.succ) (fun j => hend j.succ) (fun j => hlocal j.succ) _ hi
      have hsum : F ∣ w.length + (i-w.length) := Nat.dvd_add (hsize 0) hD
      rwa [Nat.add_sub_of_le hh] at hsum

theorem twisted_marker_grid (T : Trees) (e : Tolerances) (n : Nat) (j : Variable.Row T (n+1))
    (i : Nat)
    (hi : run isBegin ((twisted T e (n+1) j).drop i) = markerHeight T e (n+1)) :
    (copies T e n * (angleAt T e n).q) ∣ i := by
  let a := angleAt T e n
  let c := (actual T e n).c.val
  let l := copies T e n
  let N := markerHeight T e n
  let K := Twist.blocks n a.q
  let H := a.q+N
  let g (m : Fin a.q) (d : Fin K) (u : Fin c) :=
    block n a l m.val d.val (twisted T e n (fromSite T e n j (finProdFinEquiv (d,u))))
  let G (m : Fin a.q) (d : Fin K) := cat (g m d)
  let J (m : Fin a.q) := cat (G m)
  have hH : 0 < H := Nat.lt_of_lt_of_le a.pos (Nat.le_add_right _ _)
  have hl : 2 ≤ l := at_least_two T e n
  let s (d : Fin K) (u : Fin c) := fromSite T e n j (finProdFinEquiv (d,u))
  have hsize (m : Fin a.q) (d : Fin K) (u : Fin c) :
      (g m d u).length = l*a.q := block_length n a hl _ _ (size_twisted T e n (s d u))
  have hGsize (m : Fin a.q) (d : Fin K) : (G m d).length = c*(l*a.q) :=
    cat_length (fun u => hsize m d u)
  have hJsize (m : Fin a.q) : (J m).length = K*(c*(l*a.q)) :=
    cat_length (fun d => hGsize m d)
  have hw (d : Fin K) (u : Fin c) : twisted T e n (s d u) ≠ [] := by
    intro he
    have h := size_twisted T e n (s d u)
    rw [he,List.length_nil] at h
    exact a.pos.ne' h.symm
  have hbreak (m : Fin a.q) (d : Fin K) (u : Fin c) :
      lastBreak isBegin (g m d u) := by
    intro z hz
    by_cases hr : residue n a m.val d.val=0
    · obtain ⟨x,hx⟩ := (twisted_markers T e n (s d u)).1
      have ht : ∀ k, 0 < k → (repeatWord k (twisted T e n (s d u))).getLast? = some (Sum.inl x) := by
        intro k hk
        induction k with
        | zero => omega
        | succ h ih =>
          change (twisted T e n (s d u) ++ repeatWord h (twisted T e n (s d u))).getLast? = _
          rw [List.getLast?_append]
          cases h with
          | zero => simpa [repeatWord] using hx
          | succ h => rw [ih (by omega)]; rfl
      change (block n a l m.val d.val (twisted T e n (s d u))).getLast? = _ at hz
      simp only [block,hr,Nat.sub_zero,List.replicate_zero,List.append_nil,List.getLast?_append,ht (l-1) (by omega)] at hz
      have hh : Sum.inl x = z := Option.some.inj hz
      rw [← hh]
      rfl
    · change (block n a l m.val d.val (twisted T e n (s d u))).getLast? = _ at hz
      simp only [block,List.getLast?_append,List.getLast?_replicate,ite_eq_right hr] at hz
      have hh : endMark = z := Option.some.inj hz
      rw [← hh]
      decide
  have cat_break {k : Nat} (f : Fin k → List Letter) (h : ∀ i, lastBreak isBegin (f i)) :
      lastBreak isBegin (cat f) := by
    induction k with
    | zero => simp [cat,lastBreak]
    | succ k ih =>
      unfold cat
      rw [List.ofFn_succ,List.flatten_cons]
      exact NativeMarkers.lastBreak_append _ _ _ (h 0) (ih (fun i => f i.succ) (fun i => h i.succ))
  have hGbreak (m : Fin a.q) (d : Fin K) : lastBreak isBegin (G m d) := cat_break _ (hbreak m d)
  have hJbreak (m : Fin a.q) : lastBreak isBegin (J m) := cat_break _ (hGbreak m)
  have hg (m : Fin a.q) (d : Fin K) (u : Fin c) (i : Nat) (hi : run isBegin ((g m d u).drop i) = H) :
      (l*a.q) ∣ i := by
    have he := (actual_frame_anchor n a l m.val d.val N i _ hl (hw d u)
      (twisted_markers T e n (s d u)).1 (twisted_markers T e n (s d u)).2.1).mp hi
    rw [he.1]
    exact Nat.dvd_zero _
  have hGlocal (m : Fin a.q) (d : Fin K) (i : Nat) (hi : run isBegin ((G m d).drop i) = H) :
      (l*a.q) ∣ i :=
    cat_dvd_grid hH (g m d) (fun u => by rw [hsize]) (hbreak m d) (hg m d) i hi
  have hJlocal (m : Fin a.q) (i : Nat) (hi : run isBegin ((J m).drop i) = H) :
      (l*a.q) ∣ i :=
    cat_dvd_grid hH (G m) (fun d => by rw [hGsize]; exact Nat.dvd_mul_left _ _) (hGbreak m) (hGlocal m) i hi
  exact cat_dvd_grid hH J (fun m => by
    rw [hJsize]
    exact Nat.dvd_trans (Nat.dvd_mul_left _ c) (Nat.dvd_mul_left _ K)) hJbreak hJlocal i hi
end ToralAbC.Nested.DualGauge
