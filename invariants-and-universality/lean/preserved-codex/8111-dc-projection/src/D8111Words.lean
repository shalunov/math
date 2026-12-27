import IU8111Scope

/-! Internally finite strings and suffix maps. All inductions use
the membership model's own separation scheme. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1100000
set_option maxRecDepth 4300
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M}
variable {i j k : Γ → N M} {x y : Γ → Real M} {s t : Γ → Fn M}
variable {a b e : Γ → M.obj}

variable {p q : Fn M} {n m : N M}

def nilW (M : Model.{u}) := cp (0 : N M) 0
def child (w i : N M) := cp (S (lo w)) (cp i (hi w))
def first (w : N M) := look w 0
def dropW (w : N M) := tab (pred (lo w)) (fun i => look w (S i))

theorem childD (d : Num A i) (h : Num A j) : Num A (fun u => child (i u) (j u)) :=
  d.lo.s.cp (h.cp d.hi)
theorem firstD (d : Num A i) : Num A (fun u => first (i u)) :=
  d.look (Num.const 0)
theorem dropD (d : Num A i) : Num A (fun u => dropW (i u)) :=
  d.lo.pred.tab (r:=fun u j => look (i u) (S j))
    (d.up.look (Num.norm (V.last A)).s)

theorem empty_tab (h : Inside p) : tab 0 p = nilW M := by
  have z : stack p 0 = 0 := iter_zero _ (s:=fun i w => cp (p i) w)
    (fun i w => ((FnV.fixed h).call i).cp w)
  rw [tab,z]; rfl

theorem next_tab (h : Inside p) (n : N M) :
    tab (S n) p = child (tab n p) (p n) := by
  simp only [tab,child,lo_cp,hi_cp,stack_s h]

theorem tab_prefix (h : Inside p) (l : Inside q) :
    tab n p = tab n q ↔ Prefix p q n := by
  constructor
  · intro e i hi
    exact (look_tab h hi).symm.trans ((congrArg (fun w => look w i) e).trans (look_tab l hi))
  apply D.ind (r:=fun j => Prefix p q j → tab j p = tab j q) _ _ _ n
  · apply D.imp
    · apply D.allN
      let j := Num.norm (V.last (base M))
      exact (j.lt (Num.norm (V.root M)).up).imp
        (((FnV.fixed h).call j).eq ((FnV.fixed l).call j))
    let t := Num.norm (V.root M)
    exact (t.tab (FnV.fixed h)).eq (t.tab (FnV.fixed l))
  · exact fun _ => (empty_tab h).trans (empty_tab l).symm
  intro j r e
  rw [next_tab h,next_tab l,r (fun i t => e i (trans t (next j))),e j (next j)]

@[simp] theorem len_child (w i : N M) : lo (child w i) = S (lo w) := lo_cp _ _
@[simp] theorem len_nil : lo (nilW M) = 0 := lo_cp _ _
theorem at_child (w i : N M) : look (child w i) (lo w) = i := by
  rw [look,len_child,pred_s,(cut_le _ _).mpr (refl _),pop,
    iter_zero _ (s:=fun _ x => hi x) (fun _ h => h.hi),child,hi_cp,lo_cp]

theorem before_child (w i : N M) (h : n < lo w) : look (child w i) n = look w n := by
  rw [look,len_child,pred_s,cutstep h,pop_shift,child,hi_cp,hi_cp]; rfl

theorem first_child (w i : N M) (h : lo w ≠ 0) : first (child w i) = first w :=
  before_child w i ((zle (lo w)).resolve_left (Ne.symm h))

theorem shifted (w : N M) : Inside (fun i => look w (S i)) :=
  graph_exists ((Num.const w).look (Num.norm (V.root _)).s)

theorem drop_child_zero (w i : N M) (h : lo w = 0) : dropW (child w i) = nilW M := by
  rw [dropW,len_child,pred_s,h,empty_tab (shifted _)]
theorem first_child_zero (w i : N M) (h : lo w = 0) : first (child w i) = i := by
  unfold first; exact h ▸ at_child w i

theorem drop_child (w i : N M) (h : lo w ≠ 0) :
    dropW (child w i) = child (dropW w) i := by
  obtain ⟨j,e⟩ := (casesN (lo w)).resolve_left h
  unfold dropW
  rw [len_child,pred_s,e,pred_s,next_tab (shifted _)]
  have r : tab j (fun k => look (child w i) (S k)) = tab j (fun k => look w (S k)) := by
    apply (tab_prefix (shifted _) (shifted _)).mpr
    intro k u
    exact before_child w i (e.symm ▸ ss.mpr u)
  rw [r,← e,at_child]

end IU8111DC
