import J821FirstFit
open IU16410 IU823FO
noncomputable section
namespace IU821FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}

variable {s : Fn M} {a : Real M}
theorem left_in (h : Inside s) (a : Real M) : Inside (leftMove s a) :=
  graph_exists (leftD h (RV.const _) (Num.norm (V.root M)))
theorem right_in (h : Inside s) (a : Real M) : Inside (rightMove s a) :=
  graph_exists (rightD h (RV.const _) (Num.norm (V.root M)))

theorem st0 (h : Inside s) (a : Real M) : st s a 0 = cp 0 0 :=
  iter_zero _ (shiftStep h _)

theorem stS (h : Inside s) (a : Real M) (n : N M) :
    st s a (S n) = cp (cp (lo (st s a n)) (cp (leftMove s a n) (rightMove s a n)))
      (put (put (hi (st s a n)) (leftMove s a n)) (lo (rightMove s a n))) :=
  iter_succ _ (shiftStep h _) _

theorem stHist (h : Inside s) (a : Real M) (n : N M) :
    history (leftMove s a) (rightMove s a) n = lo (st s a n) := by
  apply hist_calc (c:=fun i => lo (st s a i)) (left_in h a) (right_in h a)
  · exact graph_exists (stD h (RV.const _) (Num.norm (V.root _))).lo
  · rw [st0 h,lo_cp]
  · intro i; rw [stS h,lo_cp]

theorem stWord (h : Inside s) (a : Real M) (n : N M) :
    word (leftMove s a) (rightMove s a) n = hi (st s a n) := by
  apply word_calc (c:=fun i => hi (st s a i)) (left_in h a) (right_in h a)
  · exact graph_exists (stD h (RV.const _) (Num.norm (V.root _))).hi
  · rw [st0 h,hi_cp]
  · intro i; rw [stS h,hi_cp]

theorem follows_II (h : Inside s) (a : Real M) :
    PlaysII s (leftMove s a) (rightMove s a) := by
  intro n
  rw [stHist h]; rfl

def Good (s : Fn M) (a : Real M) := ∀ j, guard (onII s) j a

theorem stCyl (h : Inside s) (d : Good s a) (n : N M) :
    InCyl a (hi (st s a n)) := by
  apply D.ind (r:=fun i => InCyl a (hi (st s a i))) _ _ _ n
  · exact inCylD (RV.const _) (stD h (RV.const _) (Num.norm (V.root _))).hi
  · rw [st0 h,hi_cp]; intro i l; rw [lo_zero] at l; exact (lt0 _ l).elim
  · intro i u
    have c : InCyl a (hi (key i (st s a i))) := by rw [key,hi_cp]; exact u
    have r := (fit_min (iiInside h) (d _) c).1
    change InCyl a (trial (onII s) (key i (st s a i)) (leftMove s a i)) at r
    rw [stS h,hi_cp]
    unfold trial key onII at r
    rw [hi_cp,lo_cp] at r
    exact r

theorem reads_input (h : Inside s) (d : Good s a) :
    input (leftMove s a) (rightMove s a) = a := by
  apply Real.by_bit
  intro i
  have p := left_in h a
  have q := right_in h a
  have l := tll (next i) ((words p q).size (S i))
  rw [read_bit p q l,stWord h]
  rw [stWord h] at l
  exact (stCyl h d (S i) i l).symm

def Stable (s : Fn M) (a : Real M) (n : N M) :=
  ∃ k, ∀ b, Agree a b k → st s b n = st s a n

theorem stableD (h : Inside s) (r : RV A x) (u : Num A i) :
    D A (fun t => Stable s (x t) (i t)) := by
  apply D.exN; apply allR
  let b := RV.view (V.last A.up)
  exact (agreeD r.up.up b (Num.norm (V.last A)).up).imp
    ((stD h b u.up.up).eq (stD h r.up.up u.up.up))

theorem step_fit (h : Inside s) (d : Good s a) (n : N M) :
    ∃ k, ∀ b, Agree a b k → chooseBlock s b n (st s a n) = leftMove s a n := by
  apply fit_local (iiInside h) (d _)
  rw [key,hi_cp]
  exact stCyl h d _

theorem stable_st (h : Inside s) (d : Good s a) (n : N M) : Stable s a n := by
  apply D.ind (r:=Stable s a) (stableD h (RV.const _) (Num.norm (V.root _))) _ _ n
  · exact ⟨0,fun b _ => (st0 h b).trans (st0 h a).symm⟩
  · rintro i ⟨j,r⟩
    obtain ⟨k,e⟩ := step_fit h d i
    refine ⟨plus j k,fun b g => ?_⟩
    have eq := r b (g.mono (leP _ _))
    have u : leftMove s b i = leftMove s a i := by
      rw [leftMove,eq]
      exact e b (g.mono (leQ _ _))
    rw [stS h,stS h]
    simp only [rightMove,eq,u]

def answer (s : Fn M) (a : Real M) := witness (rightMove s a)
theorem answerD (h : Inside s) (r : RV A x) : RV A (fun t => answer s (x t)) := by
  have u : FnV A (fun t => rightMove s (x t)) :=
    rightD h r.up (Num.norm (V.last _))
  exact u.response.tape

theorem stable_bit (h : Inside s) (d : Good s a) (i : N M) :
    ∃ k, ∀ b, Agree a b k → bit (answer s b) i = bit (answer s a) i := by
  obtain ⟨j,r⟩ := stable_st h d i
  obtain ⟨k,e⟩ := step_fit h d i
  refine ⟨plus j k,fun b g => ?_⟩
  have eq := r b (g.mono (leP _ _))
  have u : leftMove s b i = leftMove s a i := by
    rw [leftMove,eq]
    exact e b (g.mono (leQ _ _))
  unfold answer witness
  rw [(right_in h b).response.bit_tape,(right_in h a).response.bit_tape]
  simp only [response,rightMove,eq,u]

end IU821FO

