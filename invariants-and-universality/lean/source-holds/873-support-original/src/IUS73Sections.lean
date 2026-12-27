import IU873Matched
/-! Native fair sections. The two tapes are the literal even and odd
columns of the real. All counting is at the internal length 2n. -/
open IU16410 IU823FO IU881 IU821FO IU873 Classical
noncomputable section
namespace IU873Support
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M} {x y z : Γ → Real M}
variable {I a H : M.obj} {b : Real M}

variable {c d t u : Real M} {n m : N M}
theorem read_even (h : Agree t u (ev n)) : Agree (arrayTape t) (arrayTape u) n := by
  intro i l
  rw [arrayTape,arrayTape,Slots.sample_bit,Slots.sample_bit]
  exact h _ (trans (next _) (evlt l))

theorem read_odd (h : Agree t u (ev n)) : Agree (freshTape t) (freshTape u) n := by
  intro i l
  rw [freshTape,freshTape,Slots.sample_bit,Slots.sample_bit]
  exact h _ (evlt l)

theorem joined (v : Agree c d n) (w : Agree t u n) :
    Agree (join c t) (join d u) (ev n) := by
  intro j l
  have a (i : N M) (p : ev i < ev n) : i < n :=
    (split_lt i n).resolve_right fun h => nlt (sum_mono h h) p
  rcases parity j with ⟨i,rfl|rfl⟩
  · exact (join_spec c t i).1.trans ((v i (a i l)).trans (join_spec d u i).1.symm)
  exact (join_spec c t i).2.trans
    ((w i (a i (trans (next _) l))).trans (join_spec d u i).2.symm)

def sectionAt (E : Real M) (j n : N M) (x y : Real M) :=
  stage E j n (join x y)

theorem sectionD (E : Real M) (j : N M) (v : Num A i) (h : RV A x) (r : RV A y) :
    D A fun t => sectionAt E j (i t) (x t) (y t) :=
  stageD (RV.const _) (Num.const _) v (joinV h r)

theorem sectionL (E : Real M) (j n : N M) (x : Real M) : Local n (sectionAt E j n x) :=
  fun _ _ h => stageL _ _ _ _ _ ((joined (fun _ _ => rfl) h).mono (leP _ _))

theorem sectionSize (E : Real M) (j : N M) (v : Num A i) (h : RV A x) :
    Num A fun t => size (sectionAt E j (i t) (x t)) (i t) := by
  apply countD
  apply D.exR
  let a := RV.view (V.last A.up)
  exact ((Num.norm (V.last A)).up.eq (cylD a v.up.up)).and (sectionD E j v.up.up h.up.up a)

def heavy (E : Real M) (j k n : N M) (x : Real M) :=
  pow n < stretch (size (sectionAt E j n x) n) k

theorem heavyD (E : Real M) (j k : N M) : ChoiceDef M (heavy E j k) :=
  fun u x => (stretchD (Num.const _) u).lt (stretchD (sectionSize E j u x) (Num.const _))

theorem heavyL (E : Real M) (j k n : N M) : Local n (heavy E j k n) := by
  intro a b h t
  have z : size (sectionAt E j n a) n ≤ size (sectionAt E j n b) n :=
    size_mono (fun v => sectionD _ _ (Num.const _) (RV.const _) v)
      (fun v => sectionD _ _ (Num.const _) (RV.const _) v) n
      (fun _ => stageL _ _ _ _ _ ((joined h (fun _ _ => rfl)).mono (leP _ _)))
  exact tll t (stretch_mono _ z)

theorem heavy_mono (E : Real M) (j k : N M) (l : m ≤ n) (x : Real M)
    (t : heavy E j k m x) : heavy E j k n x := by
  obtain ⟨r,rfl⟩ := apart l
  have d (n) : Region M (sectionAt E j n x) :=
    fun v => sectionD E j (Num.const _) (RV.const _) v
  have a := size_mono (d m) (d (plus m r)) (plus m r) (fun y => stage_mono l (join x y))
  rw [size_scale (d m) (sectionL _ _ _ _)] at a
  have z := stretch_lt r t
  rw [stretch_swap (size _ _)] at z
  unfold heavy pow
  rw [stretch_assoc]
  exact tll z (stretch_mono _ a)

def fibre (E : Real M) (j n w : N M) (t : Real M) :=
  w = Cyl (arrayTape t) n ∧ stage E j n t

theorem fibreD (E : Real M) (j n : N M) : ChoiceDef M (fibre E j n) :=
  fun w t => (w.eq (cylD ((evenSlots M).sampleV t) (Num.const n))).and
    (stageD (RV.const E) (Num.const _) (Num.const n) t)

theorem fibreL (E : Real M) (j n w : N M) : Local (ev n) (fibre E j n w) :=
  fun _ _ h v => ⟨v.1.trans (cyl_eq (read_even h)),stageL _ _ _ _ _ (h.mono (leP _ _)) v.2⟩

theorem fibre_count (E : Real M) (j n : N M) (x : Real M) :
    size (sectionAt E j n x) n ≤ size (fibre E j n (Cyl x n)) (ev n) := by
  let f := fun w => Cyl (join x (unword w)) (ev n)
  have u : Inside f := graph_exists
    (cylD (joinV (RV.const _) (unwordD (Num.norm (V.root M)))) (Num.const _))
  have d : Region M (sectionAt E j n x) :=
    fun v => sectionD E j (Num.const _) (RV.const _) v
  apply (size_card d n).le (size_card (P:=fibre E j n (Cyl x n))
    (fun v => fibreD E j n (Num.const _) v) _) u
  · rintro _ ⟨y,rfl,t⟩
    exact ⟨_,rfl,by rw [(split_join _ _).1],sectionL _ _ _ _ _ _ (unword_agree y n) t⟩
  rintro _ _ ⟨y,rfl,_⟩ ⟨z,rfl,_⟩ e
  have v := read_odd (cyl_same.mp e)
  rw [(split_join _ _).2,(split_join _ _).2] at v
  exact seg_unword_inj (n:=n) ⟨y,rfl⟩ ⟨z,rfl⟩ (seg_iff.mpr v)

end IU873Support
