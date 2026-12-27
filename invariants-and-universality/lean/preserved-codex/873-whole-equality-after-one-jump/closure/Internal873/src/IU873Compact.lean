import IU873Fair
/-! Definable compactness for internally increasing sequences of cylinder tests.
The branch and the number bounding all the tests live in the model. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


def Live (F : N M → Real M → Prop) (w : N M) :=
  ∀ m, ∃ a, InCyl a w ∧ ¬ F m a

def branchBit (F : N M → Real M → Prop) (w : N M) :=
  if Live F (extend w 0) then (0 : N M) else 1

def grow (F : N M → Real M → Prop) (_ w : N M) :=
  extend w (branchBit F w)

variable {F : N M → Real M → Prop}

theorem liveD (d : ChoiceDef M F) (h : Num A i) :
    D A (fun t => Live F (i t)) := by
  apply D.allN
  apply D.exR
  let a := RV.view (V.last A.up)
  exact (inCylD a h.up.up).and (d (Num.norm (V.last A)).up a).neg

theorem branchD (d : ChoiceDef M F) (h : Num A i) :
    Num A (fun t => branchBit F (i t)) :=
  Num.cond (liveD d (h.lo.s.cp ((Num.const 0).cp h.hi))) (Num.const 0) (Num.const 1)

theorem growD (d : ChoiceDef M F) : Step (grow F) :=
  fun _ h => h.lo.s.cp ((branchD d h).cp h.hi)

theorem grow_live (m : ∀ {i j}, i ≤ j → ∀ a, F i a → F j a)
    (a : Real M) (n : N M) (h : Live F (Cyl a n)) :
    Live F (grow F n (Cyl a n)) := by
  unfold grow branchBit
  split
  · assumption
  next t =>
    apply byContradiction
    intro u
    obtain ⟨i,p⟩ := not_forall.mp t
    obtain ⟨j,q⟩ := not_forall.mp u
    obtain ⟨z,c,b⟩ := h (plus i j)
    have r := own z (S n)
    rw [cyl_extend,← cyl_eq (agreeCyl c)] at r
    have bit_cases : bit z n = 0 ∨ bit z n = 1 := by unfold bit; split <;> simp
    rcases bit_cases with e|e
    · rw [e] at r
      exact p ⟨z,r,fun v => b (m (leP _ _) z v)⟩
    rw [e] at r
    exact q ⟨z,r,fun v => b (m (leQ _ _) z v)⟩

theorem compact_test (d : ChoiceDef M F) (l : ∀ n, Local n (F n))
    (m : ∀ {i j}, i ≤ j → ∀ a, F i a → F j a)
    (c : ∀ a, ∃ n, F n a) : ∃ n, ∀ a, F n a := by
  apply byContradiction
  intro bad
  let w := iter (cp 0 0) (grow F)
  have wd {Δ : Type u} {B : Ctx M Δ} {j : Δ → N M} (v : Num B j) :
      Num B (fun t => w (j t)) :=
    Num.iter (s:=fun _ => grow F) (Num.const _) v
      (growD d (Num.norm (V.last _)).up (Num.norm (V.last _)))
  let f := fun i => branchBit F (w i)
  have inside : Inside f := graph_exists (branchD d (wd (Num.norm (V.root M))))
  let a := tape f
  have bit_eq (n : N M) : bit a n = branchBit F (w n) := by
    rw [show a = tape f from rfl,inside.bit_tape]
    unfold f branchBit; split <;> simp
  have inv (n : N M) : w n = Cyl a n ∧ Live F (Cyl a n) := by
    apply D.ind (r:=fun i => w i = Cyl a i ∧ Live F (Cyl a i)) _ _ _ n
    · let i := Num.norm (V.root M)
      let t := cylD (RV.const a) i
      exact ((wd i).eq t).and (liveD d t)
    · constructor
      · unfold w Cyl tab stack
        rw [iter_zero _ (growD d),iter_zero _ (s:=fun i u => cp (bit a i) u)
          (fun v z => (((RV.const a).bit).call v).cp z)]
      · intro j
        obtain ⟨b,h⟩ := not_forall.mp (fun p => bad ⟨j,p⟩ : ¬ ∀ b, F j b)
        exact ⟨b,fun i u => (lt0 i (by simpa only [Cyl,lo_tab] using u)).elim,h⟩
    intro i ih
    have u : w (S i) = grow F i (w i) := iter_succ _ (growD d) _
    rw [cyl_extend,bit_eq,← ih.1,u]
    exact ⟨rfl,by rw [ih.1];exact grow_live m _ _ ih.2⟩
  obtain ⟨n,v⟩ := c a
  obtain ⟨z,b,r⟩ := (inv n).2 n
  exact r (l n a z (agreeCyl b) v)

theorem fair_nonempty {P : Real M → Prop} (h : Fair M P) : ∃ a, P a := by
  apply byContradiction
  intro t
  obtain ⟨E,b,p⟩ := (fair_iff _).mp h 1
  obtain ⟨n,u⟩ := compact_test (F:=stage E 1)
    (fun i v => stageD (RV.const E) (Num.const _) i v) (stageL E 1)
    (fun l => stage_mono l) (fun a => (covered _ _ _).mp (p a (fun r => t ⟨a,r⟩)))
  have c : pow n ≤ charge E 1 n := (level_count n).subset (hit_count E 1 n)
    (fun _ ⟨a,r⟩ => ⟨a,r,u a⟩)
  have e := ll (stretch_mono _ c) ((bound_iff _ _).mp b n)
  rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero] at e
  exact nlt e (by simpa only [p0] using strictR (pow n) (pow_pos n))

theorem fair_false (M : Model.{u}) : ¬Fair M (fun _ => False) :=
  fun h => (fair_nonempty h).elim (fun _ f => f)

theorem fair_true (M : Model.{u}) : Fair M (fun _ => True) := by
  intro k
  refine ⟨M.empty,fun m => ⟨M.empty,?_,?_⟩,fun _ h => (h trivial).elim⟩
  · rintro _ ⟨_,_,_,_,t,_⟩
    exact (M.empty_spec _ t).elim
  · rintro _ _ ⟨_,_,_,_,t,_⟩
    exact (M.empty_spec _ t).elim

end IU873
