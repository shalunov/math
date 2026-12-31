import MartinLR.Hyp.Compact
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

/-- Termination is the greatest letter. Distinct encodings of the same
finite string form a block in numerical order. -/
def letter (w i : N M) := if i < lo w then S (look w i) else 0
def prior (i j : N M) := i ≠ 0 ∧ (j = 0 ∨ i < j)
def matchesAt (v w n : N M) := ∀ i, i < n → letter v i = letter w i
def StrictLex (v w : N M) :=
  ∃ i, matchesAt v w i ∧ prior (letter v i) (letter w i)
def Tie (v w : N M) := ∀ i, letter v i = letter w i
def KB (v w : N M) := StrictLex v w ∨ (Tie v w ∧ v < w)

theorem letterD (a : Num A I) (b : Num A J) :
    Num A (fun z => letter (I z) (J z)) :=
  Num.cond (b.lt a.lo) (a.look b).s (Num.const _)

theorem priorD (a : Num A I) (b : Num A J) : D A (fun z => prior (I z) (J z)) :=
  (a.eq (Num.const 0)).neg.and ((b.eq (Num.const 0)).or (a.lt b))

theorem matchD (a : Num A I) (b : Num A J) (c : Num A K) :
    D A (fun z => matchesAt (I z) (J z) (K z)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt c.up).imp ((letterD a.up i).eq (letterD b.up i))

theorem kbD : RelD M KB := by
  intro Γ A I J a b
  let i := Num.norm (V.last A)
  apply D.or
  · apply D.exN
    exact (matchD a.up b.up i).and (priorD (letterD a.up i) (letterD b.up i))
  apply D.and
  · apply D.allN
    exact (letterD a.up i).eq (letterD b.up i)
  exact a.lt b

theorem prior_ir (i : N M) : ¬prior i i := fun h => h.2.elim h.1 (ir _)

theorem prior_trans (a : prior i j) (b : prior j k) : prior i k :=
  ⟨a.1,b.2.imp id (trans (a.2.resolve_left b.1))⟩

theorem prior_total (h : i ≠ j) : prior i j ∨ prior j i := by
  by_cases p : i = 0
  · exact .inr ⟨fun q => h (p.trans q.symm),.inl p⟩
  by_cases q : j = 0
  · exact .inl ⟨p,.inl q⟩
  rcases total i j with (e|l)|l
  · exact (h e).elim
  · exact .inl ⟨p,.inr l⟩
  exact .inr ⟨q,.inr l⟩

theorem kb_ir (w : N M) : ¬KB w w := by
  rintro (⟨i,_,q⟩|⟨_,q⟩)
  · exact prior_ir _ q
  exact ir _ q

theorem kb_trans (a : KB u v) (b : KB v w) : KB u w := by
  rcases a with ⟨i,f,p⟩|⟨f,p⟩ <;> rcases b with ⟨j,g,q⟩|⟨g,q⟩
  · left
    rcases total i j with (rfl|l)|l
    · exact ⟨i,fun k h => (f k h).trans (g k h),prior_trans p q⟩
    · exact ⟨i,fun k h => (f k h).trans (g k (trans h l)),by rw [← g i l];exact p⟩
    exact ⟨j,fun k h => (f k (trans h l)).trans (g k h),by rw [f j l];exact q⟩
  · exact .inl ⟨i,fun k h => (f k h).trans (g k),by rw [← g i]; exact p⟩
  · exact .inl ⟨j,fun k h => (f k).trans (g k h),by rw [f j]; exact q⟩
  exact .inr ⟨fun k => (f k).trans (g k),trans p q⟩

theorem kb_total (ne : u ≠ v) : KB u v ∨ KB v u := by
  by_cases p : Tie u v
  · rcases total u v with (e|l)|l
    · exact (ne e).elim
    · exact .inl (.inr ⟨p,l⟩)
    exact .inr (.inr ⟨fun k => (p k).symm,l⟩)
  have d : LocalPred M (fun i => letter u i ≠ letter v i) :=
    fun i => ((letterD (Num.const _) i).eq (letterD (Num.const _) i)).neg
  let i := minim (fun k => letter u k ≠ letter v k)
  have l := min_spec (P:=fun k => letter u k ≠ letter v k) d (not_forall.mp p)
  have h : matchesAt u v i := fun j b => not_not.mp (l.2 j b)
  rcases prior_total l.1 with q|q
  · exact .inl (.inl ⟨i,h,q⟩)
  exact .inr (.inl ⟨i,fun k t => (h k t).symm,q⟩)

theorem eq_letter (a : i < lo w) : letter w i = S (look w i) := ite_eq_left a
theorem letter_end (a : lo w ≤ i) : letter w i = 0 := ite_eq_right (nlt a)
theorem letter_pos (a : letter w i ≠ 0) : i < lo w :=
  (split_lt _ _).resolve_right (fun b => a (letter_end b))

theorem letters (a : Pre u v) (h : i < lo u) : letter u i = letter v i := by
  rw [eq_letter h,eq_letter (tll h a.1),a.2 _ h]

theorem prefix_of_letters (a : matchesAt u v (lo u)) : Pre u v := by
  have l : lo u ≤ lo v := (total _ _).resolve_right fun h => by
    have q := a (lo v) h
    rw [eq_letter h,letter_end (refl _)] at q
    exact sn _ q
  refine ⟨l,fun j h => ?_⟩
  have q := a j h
  rw [eq_letter h,eq_letter (tll h l)] at q
  exact injS q

@[simp] theorem ext_len (w j : N M) : lo (extend w j) = S (lo w) := lo_cp _ _

theorem ext_pre (w j : N M) : Pre w (extend w j) := by
  refine ⟨.inr (by rw [ext_len];exact next _),fun i h => ?_⟩
  unfold look extend
  rw [hi_cp,lo_cp,pred_s,cutstep h,pop_shift,hi_cp]

theorem ext_last (w j : N M) : look (extend w j) (lo w) = j := by
  unfold look extend
  rw [hi_cp,lo_cp,pred_s,(cut_le _ _).mpr (refl _),pop,
    iter_zero _ (show Step (M:=M) (fun _ i => hi i) from fun _ a => a.hi),lo_cp]

theorem kb_ext (w j : N M) : KB (extend w j) w := by
  refine .inl ⟨lo w,fun _ h => (letters (ext_pre w j) h).symm,?_,.inl (letter_end (refl _))⟩
  rw [eq_letter (show lo w < lo (extend w j) by rw [ext_len]; exact next _)]
  exact sn _

end MartinLR.Hyp
