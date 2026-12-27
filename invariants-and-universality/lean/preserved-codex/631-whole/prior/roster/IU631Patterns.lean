import IU631Pass
open IU16410 IU823FO
noncomputable section
namespace IU631FO
universe u
open Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 3200
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {x y z : Γ → Real M} {i j k : Γ → N M}
variable {a b c d : Γ → M.obj}

variable {r s t : N M} {X Y Z : Real M}
theorem s1 (i j k : N M) : fst (chart i j k) = i := by simp [chart,fst]
theorem s2 (i j k : N M) : snd (chart i j k) = j := by simp [chart,snd]
theorem s3 (i j k : N M) : thd (chart i j k) = k := by simp [chart,thd]

theorem slotOK {i : N M} (r : N M) (a : i = 0 ∨ i = 1) : Slot (cp r i) := by
  unfold Slot
  rw [hi_cp,lo_cp]
  exact ⟨rfl,a⟩

def Match (i j : N M) (x y : Real M) :=
  lo i = lo j → (Tail x y ↔ i = j)

theorem apart (i j : N M) (a : r ≠ s) (X Y : Real M) :
    Match (cp r i) (cp s j) X Y := by
  intro e
  rw [lo_cp,lo_cp] at e
  exact (a e).elim

def label (x y : Real M) : N M := if Tail x y then 0 else 1
theorem labelOK (x y : Real M) : label x y = 0 ∨ label x y = 1 := by
  unfold label
  split <;> simp

theorem paired (r : N M) (x y : Real M) :
    Match (cp r 0) (cp r (label x y)) x y := by
  intro _
  unfold label
  constructor
  · intro t
    rw [ite_eq_left t]
  · intro e
    apply Classical.byContradiction
    intro h
    rw [ite_eq_right h] at e
    exact nz (cp_inj e).2.symm

theorem makeChart {i j k : N M} (a : Mixed (lo i) (lo j) (lo k))
    (u : Slot i) (v : Slot j) (w : Slot k)
    (di : cp (lo i) 0 = i ∨ cp (lo i) 0 = j ∨ cp (lo i) 0 = k)
    (dj : cp (lo j) 0 = i ∨ cp (lo j) 0 = j ∨ cp (lo j) 0 = k)
    (dk : cp (lo k) 0 = i ∨ cp (lo k) 0 = j ∨ cp (lo k) 0 = k) : Chart (chart i j k) := by
  unfold Chart Used
  simp only [s1,s2,s3]
  exact ⟨trivial,a,by rintro _ (rfl|rfl|rfl); exact ⟨u,di⟩; exact ⟨v,dj⟩; exact ⟨w,dk⟩⟩

theorem assign (h : Mixed r s t) (x y z : Real M) :
    ∃ i j k, Chart (chart i j k) ∧ lo i = r ∧ lo j = s ∧ lo k = t ∧
    Match i j x y ∧ Match i k x z ∧ Match j k y z := by
  have a (i : N M) := slotOK (i:=0) i (.inl rfl)
  by_cases e : r = s
  · subst s
    have n : r ≠ t := fun f => h ⟨rfl,f⟩
    refine ⟨cp r 0,cp r (label x y),cp t 0,?_,lo_cp _ _,lo_cp _ _,lo_cp _ _,
      paired _ _ _,apart _ _ n _ _,apart _ _ n _ _⟩
    apply makeChart _ (a _) (slotOK _ (labelOK _ _)) (a _) <;> simp [h]
  by_cases f : r = t
  · subst t
    refine ⟨cp r 0,cp s 0,cp r (label x z),?_,lo_cp _ _,lo_cp _ _,lo_cp _ _,
      apart _ _ e _ _,paired _ _ _,apart _ _ (Ne.symm e) _ _⟩
    apply makeChart _ (a _) (a _) (slotOK _ (labelOK _ _)) <;> simp [h]
  by_cases g : s = t
  · subst t
    refine ⟨cp r 0,cp s 0,cp s (label y z),?_,lo_cp _ _,lo_cp _ _,lo_cp _ _,
      apart _ _ e _ _,apart _ _ e _ _,paired _ _ _⟩
    apply makeChart _ (a _) (a _) (slotOK _ (labelOK _ _)) <;> simp [h]
  · refine ⟨cp r 0,cp s 0,cp t 0,?_,lo_cp _ _,lo_cp _ _,lo_cp _ _,
      apart _ _ e _ _,apart _ _ f _ _,apart _ _ g _ _⟩
    apply makeChart _ (a _) (a _) (a _) <;> simp [h]

def pack3 (r s : N M) (x y z : Real M) :=
  tape (fun a => if lo a = r then bit x (hi a)
    else if lo a = s then bit y (hi a) else bit z (hi a))

theorem packed (r s t : N M) (x y z : Real M) :
    col (pack3 r s x y z) t = if t = r then x else if t = s then y else z := by
  have h : Inside (fun a => if lo a = r then bit x (hi a)
      else if lo a = s then bit y (hi a) else bit z (hi a)) := graph_exists (by wordsM)
  apply Real.by_bit
  intro i
  rw [atCol,pack3,h.bit_tape,lo_cp,hi_cp]
  split <;> first | exact bit_bool _ _ | split <;> exact bit_bool _ _

theorem agree3 (a : Match r s X Y) (b : Match r t X Z) (c : Match s t Y Z) :
    ∃ x, Tail (col x r) X ∧ Tail (col x s) Y ∧ Tail (col x t) Z := by
  refine ⟨pack3 r s X Y Z,?_,?_,?_⟩
  · rw [packed,ite_eq_left rfl]; exact eqTail _
  · rw [packed]
    split
    next e => exact (a (congrArg lo e.symm)).mpr e.symm
    next => rw [ite_eq_left rfl]; exact eqTail _
  · rw [packed]
    split
    next e => exact (b (congrArg lo e.symm)).mpr e.symm
    next =>
      split
      next e => exact (c (congrArg lo e.symm)).mpr e.symm
      next => exact eqTail _

theorem split3 (a : Match r s X Y) (b : Match r t X Z) (c : Match s t Y Z)
    {x : Real M} (u : Tail (col x r) X) (v : Tail (col x s) Y) (w : Tail (col x t) Z) :
    Split (chart r s t) x := by
  have e (i j : N M) (h : Used (chart r s t) i) (k : Used (chart r s t) j)
      (l : lo i = lo j) (d : Tail (col x i) (col x j)) : i = j := by
    simp only [Used,s1,s2,s3] at h k
    rcases h with rfl|rfl|rfl <;> rcases k with rfl|rfl|rfl
    · rfl
    · exact (a l).mp ((tailChange u v).mp d)
    · exact (b l).mp ((tailChange u w).mp d)
    · exact ((a l.symm).mp ((tailChange u v).mp (revTail d))).symm
    · rfl
    · exact (c l).mp ((tailChange v w).mp d)
    · exact ((b l.symm).mp ((tailChange u w).mp (revTail d))).symm
    · exact ((c l.symm).mp ((tailChange v w).mp (revTail d))).symm
    · rfl
  intro i h l
  exact nz (cp_inj (e _ _ h.1 h.2 (by rw [lo_cp,lo_cp]) l)).2.symm

theorem represented (h : Mixed r s t) (X Y Z : Real M) :
    ∃ p x, Chart p ∧ Split p x ∧ lo (fst p) = r ∧ lo (snd p) = s ∧ lo (thd p) = t ∧
    Tail (col x (fst p)) X ∧ Tail (col x (snd p)) Y ∧ Tail (col x (thd p)) Z := by
  obtain ⟨i,j,k,chartOK,ir,js,kt,a,b,c⟩ := assign h X Y Z
  obtain ⟨x,u,v,w⟩ := agree3 a b c
  refine ⟨_,x,chartOK,split3 a b c u v w,?_⟩
  rw [s1,s2,s3]
  exact ⟨ir,js,kt,u,v,w⟩
end IU631FO
