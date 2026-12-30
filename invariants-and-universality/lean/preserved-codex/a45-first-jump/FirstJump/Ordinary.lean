import FirstJump.Statements

open Set MeasureTheory
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR (At Cone Lift)
open RR.Enum

namespace FirstJump
noncomputable section
open scoped Classical

variable {x r : Tape} {H : ActualDegrees → ActualDegrees}

theorem cone_cofinal {P : Tape → Prop} (p : Cone P) : Cofinal P := by
  obtain ⟨c,h⟩ := p
  exact fun b => ⟨join (b,c),(join_projects _ _).1,h _ (join_projects _ _).2⟩

theorem cofinal_cone {P Q : Tape → Prop} (p : Cofinal P) (q : Cone Q) :
    Cofinal (fun x => P x ∧ Q x) := by
  obtain ⟨c,h⟩ := q
  intro b
  obtain ⟨a,v,g⟩ := p (join (b,c))
  exact ⟨a,ActualTuringLe.trans (join_projects _ _).1 v,g,
    h a (ActualTuringLe.trans (join_projects _ _).2 v)⟩

theorem jump_strict (x : Tape) : ¬ ActualTuringLe (jumpTape x) x := by
  intro h
  let d : Tape := fun i => !(jumpTape x (stackQuery (Nat.pair i i)))
  have t : ActualTotalRecursiveIn (tapeOracle x)
      (fun i => tapeNat (jumpTape x) (stackQuery (Nat.pair i i))) :=
    ActualTotalRecursiveIn.comp h (.comp (stackQuery_recursive _) (.pair .id .id))
  have c : Check (tapeOracle x) (fun i => d i = true) :=
    (Check.eq t .zero).congr fun i => by simp [d,tapeNat]
  obtain ⟨e,l⟩ := (RR.Prediction.semi_iff x d).mp (semi_check c)
  have k := RR.W_index e x e
  rw [l] at k
  simp [d] at k

theorem random_not_computed (h : MartinLofRelative x r) : ¬ ActualTuringLe r x := by
  intro l
  have c : Check (tapeOracle x) (fun i => x i = true) :=
    (Check.eq (lookup .id) (.const 1)).congr fun i => by simp [tapeNat]
  obtain ⟨e,v⟩ := (RR.Prediction.semi_iff x x).mp (semi_check c)
  have k := RR.relative_complete (ActualTuringLe.refl x)
    ⟨e,congrArg actualDegree v⟩ ⟨r,l,h⟩
  exact jump_strict x ((actualDegree_eq_iff _ _).mp k).2

theorem jump_invariant : RR.Invariant jumpTape := by
  intro x y e
  obtain ⟨u,v⟩ := (actualDegree_eq_iff _ _).mp e
  exact (actualDegree_eq_iff _ _).mpr ⟨jumpTape_mono u,jumpTape_mono v⟩

theorem identity_measurable (h : ∃ f, Measurable f ∧ Lift H f) :
    MeasurableSet {x | H (actualDegree x) = actualDegree x} := by
  obtain ⟨f,m,v⟩ := h
  have e : {x | H (actualDegree x) = actualDegree x} =
      {x | CompilesTape (f x) x} ∩ {x | CompilesTape x (f x)} := by
    ext x
    simp only [mem_ofPred_eq,v x,mem_inter_iff,tape_compiler]
    exact actualDegree_eq_iff _ _
  rw [e]
  exact (compilesTape_measurable _ _ m measurable_id).inter
    (compilesTape_measurable _ _ measurable_id m)

theorem dichotomy (h : ∃ f, Measurable f ∧ Lift H f)
    (a : Cone (At H ActualTuringLe)) :
    Cone (fun x => H (actualDegree x) = actualDegree x) ∨ Cone (At H RR.Strict) := by
  by_cases q : Cofinal (fun x => H (actualDegree x) = actualDegree x)
  · exact Or.inl (RR.cone_of_cofinal (identity_measurable h)
      (fun e u => (congrArg H e).symm.trans (u.trans e)) q)
  apply Or.inr
  obtain ⟨b,n⟩ := not_forall.mp q
  obtain ⟨c,w⟩ := a
  refine ⟨join (b,c),fun x l => ?_⟩
  obtain ⟨y,g,t⟩ := w x (ActualTuringLe.trans (join_projects _ _).2 l)
  exact ⟨y,g,t,fun u => n ⟨x,ActualTuringLe.trans (join_projects _ _).1 l,
    g.trans ((actualDegree_eq_iff _ _).mpr ⟨u,t⟩)⟩⟩

theorem share_in_interval (a : Cone (At H Interval)) (r : Cone (At H RR.RandomBelow)) :
    Cone (At H Shared) := by
  obtain ⟨b,h⟩ := a.inter r
  refine ⟨b,fun x l => ?_⟩
  obtain ⟨⟨v,s,_,u⟩,y,e,z,t,m⟩ := h x l
  have q := ((actualDegree_eq_iff _ _).mp (e.symm.trans s)).1
  exact ⟨y,e,z,m,(t.trans q).trans u,t⟩

theorem upper_eq (a : Cone (At H Interval)) (j : Cone (At H AboveJump)) :
    Cone (fun x => H (actualDegree x) = actualDegree (jumpTape x)) := by
  obtain ⟨b,h⟩ := a.inter j
  refine ⟨b,fun x l => ?_⟩
  obtain ⟨⟨v,s,_,u⟩,y,e,t⟩ := h x l
  exact s.trans ((actualDegree_eq_iff _ _).mpr
    ⟨u,ActualTuringLe.trans t ((actualDegree_eq_iff _ _).mp (e.symm.trans s)).1⟩)

theorem shared_nonbase
    (swap : ∀ x r z : Tape, MartinLofRelative x r → MartinLofRelative (join (x,r)) z →
      MartinLofRelative (join (x,z)) r) (s : At H Shared x) : At H Nonbase x := by
  obtain ⟨y,e,r,m,l,t⟩ := s
  exact ⟨y,e,r,l,t,fun ⟨z,h,k⟩ => random_not_computed (swap x r z m h) k⟩

theorem nonbase_tested {m : Tape} (n : At H Nonbase x) (a : At H ActualTuringLe x)
    (rm : MartinLofRelative x m) (lc : LeftCE x m)
    (u : ActualTuringLe (jumpTape x) (join (x,m))) : At H Tested x := by
  obtain ⟨y,e,d,l,t,h⟩ := n
  obtain ⟨v,g,w⟩ := a
  have z : ¬MartinLofRelative (join (x,d)) m := fun k => h ⟨m,k,l.trans u⟩
  unfold MartinLofRelative at z
  push Not at z
  obtain ⟨p,b,k,s⟩ := z
  have q : ActualTuringLe x y := w.trans ((actualDegree_eq_iff _ _).mp (g.symm.trans e)).1
  exact ⟨y,e,m,rm,lc,p,p,recursive_oracle_mono (join_upper q t) b,
    recursive_oracle_mono (join_upper (le_jumpTape x) l) b,fun j => ⟨s j,by simp,k j⟩⟩

theorem tests_force_strict (a : At H ActualTuringLe x) (t : At H Tested x) :
    At H RR.Strict x := by
  obtain ⟨y,v,m,r,_,p,q,h,_,g⟩ := t
  obtain ⟨z,e,u⟩ := a
  refine ⟨y,v,u.trans ((actualDegree_eq_iff _ _).mp (e.symm.trans v)).1,fun l => ?_⟩
  obtain ⟨n,w⟩ := r p (recursive_oracle_mono l h)
    (fun n => (measure_mono_ae (ae_le_set.mpr (g n).2.1)).trans (g n).2.2)
  exact w (g n).1
end
end FirstJump
