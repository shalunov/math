import IU873Record
/-! Agreement with the nominal machine on total programs, one instruction
and one input at a time. Recursive calls decrease in the internal order. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


abbrev cell (M : Model.{u}) := IU823FO.Machine.entry M

def unroll (v w : Fn M) (x : N M) :=
  iter (v (lo x)) (fun a b => w (cp (lo x) (cp a b))) (hi x)

theorem pair_of_hi {x : N M} (h : hi x ≠ 0) : cp (lo x) (hi x) = x := by
  have e := (pick_iff 0 (fun b => ∃ a, cp a b = x) (hi x)).mp rfl
  obtain ⟨⟨a,q⟩,_⟩|t := e
  · have k : lo x = a := by rw [← q,lo_cp]
    rwa [k]
  exact (h t.1).elim

theorem pre_lt {x : N M} (h : hi x ≠ 0) : preArg x < x := by
  obtain ⟨k,e⟩ := (casesN (hi x)).resolve_left h
  apply tll _ (.inl (pair_of_hi h))
  unfold preArg
  apply cp_lt
  rw [e,pred_s];exact strictR _ (next _)

theorem unroll_zero (v : Fn M) {w : Fn M} (hw : Inside w) {x : N M} (h : hi x = 0) :
    unroll v w x = v (lo x) := by
  unfold unroll
  rw [h,iter_zero _ (s:=fun a b => w (cp (lo x) (cp a b)))
    (fun a b => (FnV.fixed hw).call ((Num.const _).cp (a.cp b)))]

theorem unroll_succ (v : Fn M) {w : Fn M} (hw : Inside w) {x : N M} (h : hi x ≠ 0) :
    unroll v w x = w (cp (lo x) (cp (pred (hi x)) (unroll v w (preArg x)))) := by
  obtain ⟨k,e⟩ := (casesN (hi x)).resolve_left h
  unfold unroll preArg
  rw [lo_cp,hi_cp,e,pred_s,iter_succ _ (s:=fun a b => w (cp (lo x) (cp a b)))
    (fun a b => (FnV.fixed hw).call ((Num.const _).cp (a.cp b)))]

theorem seqS (a b : N M) : S a = S b ↔ a = b := ⟨injS,congrArg S⟩
theorem oneS : (1 : N M) = S 0 := rfl

theorem line_sound {F : M.obj} {r i ins x y : N M}
    (row : IU823FO.Machine.Row o F i ins f)
    (old : ∀ j, j < i → ∀ t, avail r j t → tag r j t = cell M F j t)
    (pre : ∀ t, t < x → tag r i t = f t)
    (h : line o r i ins x y) : y = f x := by
  rcases row with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨a,rfl,rfl⟩|
    ⟨j,hj,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,seek⟩⟩|
    ⟨j,k,hj,hk,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨j,k,l,hj,hk,hl,rfl,rfl⟩
  all_goals simp only [line,lo_cp,hi_cp,unary,binary,oneS,seqS,sn,Ne.symm (sn _),
    or_false,false_or,false_and,and_false,true_and] at h
  · exact h
  · exact h
  · exact h
  · rw [h.2.2,old j hj _ h.2.1]
  · rw [h.2.2,old j hj _ h.2.1]
  · rw [h.2.2,old j hj _ h.2.1]
  · obtain ⟨_,a,b,c⟩ := h
    apply IU823FO.Machine.Smallest.eq (P:=fun z => cell M F j (cp x z) = 0) _ (seek x)
    rw [old j hj _ a] at b
    exact ⟨b,fun z u => by dsimp only; rw [← old j hj _ (c z u).1];exact (c z u).2⟩
  · obtain ⟨_,_,a,b,rfl⟩ := h
    rw [old j hj _ b,old k hk _ a]
  · obtain ⟨_,_,a,b,rfl⟩ := h
    rw [old j hj _ a,old k hk _ b]
  · change y = unroll (cell M F j) (cell M F k) x
    rcases h.2.2 with ⟨z,a,rfl⟩|⟨z,l,a,rfl⟩
    · rw [unroll_zero _ (show Inside (cell M F k) from fnVal M _) z,old j hj _ a]
    · rw [unroll_succ _ (show Inside (cell M F k) from fnVal M _) z,old k hk _ a,recArg,pre _ l];rfl
  · obtain ⟨_,_,_,u,v,w,e⟩ := h
    rw [old j hj _ u,old k hk _ v,old l hl _ w] at e
    rcases e with ⟨e,rfl⟩|⟨e,rfl⟩
    · exact (ite_eq_left e).symm
    · exact (ite_eq_right e).symm
end IU873.Machine
