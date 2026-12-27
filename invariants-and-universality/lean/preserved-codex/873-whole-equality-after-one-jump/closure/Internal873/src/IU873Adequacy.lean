import IU873Sound
/-! Bounds needed to extend a finite record by one more row. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


def frame (f : Fn M) (x : N M) :=
  cp (lo x) (cp (pred (hi x)) (f (preArg x)))

def demand (F : M.obj) (i ins x : N M) :=
  let f := cell M F i
  S (plus (plus x (lo x))
    (plus (cell M F (hi (hi ins)) x) (plus (cp x (f x)) (frame f x))))

theorem demand_in (F : M.obj) (i ins : N M) : Inside (demand F i ins) := by
  apply graph_exists
  unfold demand frame preArg cell IU823FO.Machine.entry
  dsimp only
  fw

theorem line_complete {F : M.obj} {r i ins x : N M}
    (row : IU823FO.Machine.Row o F i ins (cell M F i))
    (old : ∀ j, j < i → ∀ t, t < demand F i ins x →
      avail r j t ∧ tag r j t = cell M F j t)
    (pre : ∀ t, t < x → tag r i t = cell M F i t) :
    line o r i ins x (cell M F i x) := by
  have u (j) (v : j < i) := old j v x (ltS.mpr (ll (leP _ _) (leP _ _)))
  have small (j) (v : j < i) := old j v (lo x) (ltS.mpr (ll (leQ _ _) (leP _ _)))
  have outer (j) (v : j < i) := old j v (cell M F (hi (hi ins)) x)
    (ltS.mpr (ll (leP _ _) (leQ _ _)))
  have seek (j) (v : j < i) := old j v (cp x (cell M F i x))
    (ltS.mpr (ll (ll (leP _ _) (leQ _ _)) (leQ _ _)))
  have step (j) (v : j < i) := old j v (frame (cell M F i) x)
    (ltS.mpr (ll (ll (leQ _ _) (leQ _ _)) (leQ _ _)))
  rcases row with ⟨rfl,e⟩|⟨rfl,e⟩|⟨a,rfl,e⟩|
    ⟨j,hj,⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩⟩|
    ⟨j,k,hj,hk,⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩⟩|⟨j,k,l,hj,hk,hl,rfl,e⟩
  all_goals simp only [line,lo_cp,hi_cp,unary,binary,oneS,seqS,sn,Ne.symm (sn _),
    or_false,false_or,false_and,and_false,true_and]
  · exact congrFun e x
  · exact congrFun e x
  · exact congrFun e x
  · exact ⟨hj,(u j hj).1,(congrFun e x).trans (congrArg S (u j hj).2.symm)⟩
  · exact ⟨hj,(u j hj).1,(congrFun e x).trans (congrArg lo (u j hj).2.symm)⟩
  · exact ⟨hj,(u j hj).1,(congrFun e x).trans (congrArg hi (u j hj).2.symm)⟩
  · refine ⟨hj,(seek j hj).1,(seek j hj).2.trans (e x).1,fun z h => ?_⟩
    have d := old j hj (cp x z) (trans (cp_lt (strictR x h))
      (ltS.mpr (ll (ll (leP _ _) (leQ _ _)) (leQ _ _))))
    exact ⟨d.1,fun t => (e x).2 z h (d.2.symm.trans t)⟩
  · simp only [hi_cp] at outer
    refine ⟨hj,hk,(u k hk).1,?_⟩
    rw [(u k hk).2]
    exact ⟨(outer j hj).1,(congrFun e x).trans (outer j hj).2.symm⟩
  · refine ⟨hj,hk,(u j hj).1,(u k hk).1,?_⟩
    rw [(u j hj).2,(u k hk).2];exact congrFun e x
  · refine ⟨hj,hk,?_⟩
    have eq : cell M F i = unroll (cell M F j) (cell M F k) := e
    have inK : Inside (cell M F k) := fnVal _ _
    by_cases z : hi x = 0
    · exact .inl ⟨z,(small j hj).1,(congrFun eq x).trans
        ((unroll_zero _ inK z).trans (small j hj).2.symm)⟩
    · refine .inr ⟨z,pre_lt z,?_⟩
      rw [recArg,pre _ (pre_lt z)]
      refine ⟨(step k hk).1,?_⟩
      exact (congrFun eq x).trans ((unroll_succ _ inK z).trans (by
        rw [← eq];exact (step k hk).2.symm))
  · refine ⟨hj,hk,hl,(u j hj).1,(u k hk).1,(u l hl).1,?_⟩
    rw [(u j hj).2,(u k hk).2,(u l hl).2,e]
    dsimp only
    split
    next t => exact .inl ⟨t,rfl⟩
    next t => exact .inr ⟨t,rfl⟩

end IU873.Machine
