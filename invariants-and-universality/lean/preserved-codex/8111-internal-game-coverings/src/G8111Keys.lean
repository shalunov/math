import G8111Ordinary

/-! At even lengths read the original round key. At odd lengths retain the new first move as well. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {A B X Y Z f g h p s x y : M.obj} {n m k : N M}
variable {T U R : Tree M} {r : Prop} {q t : M.obj}


def index (r : Prop) (n : N M) := if r then ev n else S (ev n)

theorem index_turn (r : Prop) (n : N M) : Turn r (index r n) := by
  by_cases h : r
  · rw [index,ite_eq_left h,turn_even]; exact h
  rw [index,ite_eq_right h,turn_odd]; exact h

theorem turn_index (h : Turn r n) : index r (lo (div2 n)) = n := by
  rcases parity n with ⟨i,rfl|rfl⟩
  · rw [index,div_even,lo_cp,ite_eq_left ((turn_even r _).mp h)]
  rw [index,div_odd,lo_cp,ite_eq_right ((turn_odd r _).mp h)]

theorem round_index (r : Prop) (n : N M) : lo (div2 (index r n)) = n := by
  by_cases h : r
  · rw [index,ite_eq_left h,div_even,lo_cp]
  rw [index,ite_eq_right h,div_odd,lo_cp]

theorem round_le (r : Prop) (n : N M) : ev n ≤ index r n := by
  unfold index; split
  · exact refl _
  exact le_of_lt (next _)

def keyAt (r : Prop) (w : Plays M) (n : N M) :=
  if r then Reach.key w n else cp (Reach.key w n) (w.1.val n)

def address (M : Model.{u}) (r : Prop) (f : M.obj) :=
  keyAt r (separate M f) (lo (div2 (depth (ordinary M) f)))

theorem addressD (r : Prop) (v : V C a) : Num C (fun z => address M r (a z)) := by
  let n := ((FnV.fixed (compDiv (fun _ : N M => 0)).1).call (depthD (ordinary M) v)).lo
  let u := n.cp (Num.history (firstD v) (lastD v) n)
  unfold address keyAt
  by_cases h : r
  · simp only [ite_eq_left h]; exact u
  simp only [ite_eq_right h]; exact u.cp ((firstD v).call n)

def segment (r : Prop) (w : Plays M) (n : N M) :=
  cut (weave w) (index r n)

theorem segment_mem (r : Prop) (w : Plays M) (n : N M) :
    M.mem (segment r w n) (turns (ordinary M) r M.omega) :=
  (weave_path w).own (index_turn r n) (index r n).ok

theorem segment_read (r : Prop) (w : Plays M) (n : N M) :
    address M r (segment r w n) = keyAt r w n := by
  let f := segment r w n
  have ne : (plays M).near (separate M f) w n := by
    constructor
    · intro i l
      change asN M (read M (cut (weave w) (index r n)) (ev i).v) = _
      rw [cut_get _ (tll (trans (next _) (evlt l)) (round_le r _)),weave_even,asN_v]
    intro i l
    change asN M (read M (cut (weave w) (index r n)) (S (ev i)).v) = _
    rw [cut_get _ (tll (evlt l) (round_le r _)),weave_odd,asN_v]
  have e := (Reach.key_iff _ _ _).mpr ne
  have d : depth (ordinary M) f = index r n := (weave_path w).depth_eq _
  change address M r f = _
  rw [address,d,round_index,keyAt,keyAt,e]
  by_cases h : r
  · rw [ite_eq_left h,ite_eq_left h]
  have a : ev n < index r n := by rw [index,ite_eq_right h]; exact next _
  rw [ite_eq_right h,ite_eq_right h]
  have g : (separate M f).1.val n = w.1.val n := by
    change asN M (read M (cut (weave w) (index r n)) (ev n).v) = _
    rw [cut_get _ a,weave_even,asN_v]
  rw [g]

theorem segment_surj (h : M.mem f (turns (ordinary M) r M.omega)) :
    ∃ w n, segment r w n = f := by
  obtain ⟨a,b,_⟩ := (turns_iff _ _ _ _).mp h
  exact ⟨separate M f,lo (div2 (depth (ordinary M) f)),by rw [segment,turn_index b,realize a]⟩

theorem key_prefix {w z : Plays M} (e : Reach.key w n = Reach.key z m) :
    n = m ∧ cut (weave w) (ev n) = cut (weave z) (ev m) := by
  have a : n = m := (cp_inj e).1
  subst m
  have b := (Reach.key_iff _ _ _).mp e
  refine ⟨rfl,?_⟩
  apply ((weave_path w).1.clip (down _)).extN ((weave_path z).1.clip (down _))
  intro j l
  rw [clip_get _ l,clip_get _ l]
  rcases parity j with ⟨i,rfl|rfl⟩
  · have d : i < n := (split_lt i n).resolve_right fun t =>
      nlt (ll (monoL _ t) (monoR _ t)) l
    rw [weave_even,weave_even,b.1 i d]
  have d : i < n := (split_lt i n).resolve_right fun t =>
    nlt (ll (ll (monoL _ t) (monoR _ t)) (le_of_lt (next _))) l
  rw [weave_odd,weave_odd,b.2 i d]

theorem segment_eq {w z : Plays M} (e : keyAt r w n = keyAt r z m) :
    segment r w n = segment r z m := by
  unfold segment index
  unfold keyAt at e
  by_cases h : r
  · simp only [ite_eq_left h] at e ⊢
    exact (key_prefix e).2
  simp only [ite_eq_right h] at e ⊢
  obtain ⟨b,t⟩ := cp_inj e
  obtain ⟨rfl,c⟩ := key_prefix b
  rw [(weave_path w).edge,(weave_path z).edge,c,weave_even,weave_even,t]

theorem address_inj (u : M.mem f (turns (ordinary M) r M.omega))
    (v : M.mem g (turns (ordinary M) r M.omega)) (e : address M r f = address M r g) :
    f = g := by
  obtain ⟨w,n,rfl⟩ := segment_surj u
  obtain ⟨z,m,rfl⟩ := segment_surj v
  rw [segment_read,segment_read] at e
  exact segment_eq e

end IU8111DC.TreeGame
