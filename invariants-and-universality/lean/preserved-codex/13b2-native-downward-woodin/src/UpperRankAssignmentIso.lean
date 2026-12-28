import UpperRankLowRepresentatives
import IU13BGmWords

set_option autoImplicit false
set_option warningAsError true

namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

variable {M : ZFCModel.{0}} {n U Y S T c : M.obj}

/-- An internal bijection of the full finite-tuple sets reads the
original model-coded isomorphism at each actual internal coordinate. -/
structure AssignmentIso (M : ZFCModel.{0}) (n S T c p : M.obj) : Prop where
  map : M.Map p S T
  inj : M.InjOn p S
  onto : M.Onto p S T
  reads : ∀ s i, M.mem s S → M.mem i n → M.app (M.app p s) i = M.app c (M.app s i)

theorem actual_assignment_iso (cs : codes M n U S) (ct : codes M n Y T)
    (cm : M.Map c U Y) (ci : M.InjOn c U) (co : M.Onto c U Y) :
    ∃ p, AssignmentIso M n S T c p := by
  obtain ⟨d,dm,_,_,di⟩ := inverse cm ci co
  have cd (y : M.obj) (hy : M.mem y Y) : M.app c (M.app d y) = y := by
    obtain ⟨x,xu,rfl⟩ := co _ hy
    rw [di _ xu]
  obtain ⟨A,ac⟩ := M.cartesian n Y
  obtain ⟨B,bc⟩ := M.cartesian n U
  obtain ⟨_,r⟩ := M.relate S T (push n (M.env c))
    (fun u => ∀ i x y, M.mem i (u 2) → M.atPair (u 0) i x → M.atPair (u 1) i y →
      M.atPair (u 3) x y) (by sets16410)
  change M.Rel S T _ (fun s t => ∀ i x y, M.mem i n → M.atPair s i x → M.atPair t i y →
    M.atPair c x y) at r
  obtain ⟨p,pm,chosen⟩ := select r (fun s hs => by
    have sm := (cs _).mp hs
    obtain ⟨t,tm,_,rule⟩ := internal_compose_graph sm cm ac
    refine ⟨t,(ct _).mpr tm,fun i x y _ q z => ?_⟩
    obtain ⟨u,a,b⟩ := (rule _ _).mp z
    exact ((map_at sm a).symm.trans (map_at sm q)) ▸ b)
  have rd (s i : M.obj) (hs : M.mem s S) (hi : M.mem i n) :
      M.app (M.app p s) i = M.app c (M.app s i) := by
    have sm := (cs _).mp hs
    have tm := (ct _).mp (pm.2 _ hs).1
    exact (map_at cm (chosen _ hs _ _ _ hi (sm.2 _ hi).2 (tm.2 _ hi).2)).symm
  refine ⟨p,pm,?_,?_,rd⟩
  · intro s t hs ht eq
    have sm := (cs _).mp hs
    have tm := (cs _).mp ht
    apply IU13B.ModelBT.Wadge.map_eq sm tm
    intro i hi
    exact ci _ _ (sm.2 _ hi).1 (tm.2 _ hi).1
      ((rd _ _ hs hi).symm.trans ((congrArg (fun u => M.app u i) eq).trans (rd _ _ ht hi)))
  · intro t ht
    have tm := (ct _).mp ht
    obtain ⟨s,sm,_,rule⟩ := internal_compose_graph tm dm bc
    have hs := (cs _).mpr sm
    refine ⟨s,hs,IU13B.ModelBT.Wadge.map_eq ((ct _).mp (pm.2 _ hs).1) tm ?_⟩
    intro i hi
    have p' := (rule _ _).mpr ⟨_,(tm.2 _ hi).2,(dm.2 _ (tm.2 _ hi).1).2⟩
    rw [rd _ _ hs hi,map_at sm p']
    exact cd _ (tm.2 _ hi).1

theorem AssignmentIso.column_iff {p s t i : M.obj} (e : AssignmentIso M n S T c p)
    (cs : codes M n U S) (ct : codes M n Y T) (ci : M.InjOn c U)
    (hs : M.mem s S) (ht : M.mem t S) :
    column M n U s t i ↔ column M n Y (M.app p s) (M.app p t) i := by
  have sm := (cs _).mp hs
  have tm := (cs _).mp ht
  constructor
  · intro old
    exact ⟨(ct _).mp (e.map.2 _ hs).1,(ct _).mp (e.map.2 _ ht).1,
      fun k hk ne => (e.reads _ _ hs hk).trans
        ((congrArg (M.app c) (old.2.2 _ hk ne)).trans (e.reads _ _ ht hk).symm)⟩
  · intro new
    exact ⟨sm,tm,fun k hk ne =>
      ci _ _ (sm.2 _ hk).1 (tm.2 _ hk).1 ((e.reads _ _ hs hk).symm.trans
        ((new.2.2 _ hk ne).trans (e.reads _ _ ht hk)))⟩

theorem AssignmentIso.atom_read {p s i j : M.obj} (e : AssignmentIso M n S T c p)
    (cs : codes M n U S) (ci : M.InjOn c U) (hs : M.mem s S) (hi : M.mem i n) (hj : M.mem j n)
    (iso : ∀ x y, M.mem x U → M.mem y U → (M.mem (M.app c x) (M.app c y) ↔ M.mem x y))
    (b : Prop) :
    ((b ∧ M.app (M.app p s) i = M.app (M.app p s) j) ∨
        (¬b ∧ M.mem (M.app (M.app p s) i) (M.app (M.app p s) j))) ↔
    ((b ∧ M.app s i = M.app s j) ∨ (¬b ∧ M.mem (M.app s i) (M.app s j))) := by
  have sm := (cs _).mp hs
  rw [e.reads _ _ hs hi,e.reads _ _ hs hj]
  have eq : M.app c (M.app s i) = M.app c (M.app s j) ↔ M.app s i = M.app s j :=
    ⟨ci _ _ (sm.2 _ hi).1 (sm.2 _ hj).1,congrArg (M.app c)⟩
  exact or_congr (and_congr_right (fun _ => eq))
    (and_congr_right (fun _ => iso _ _ (sm.2 _ hi).1 (sm.2 _ hj).1))

end IU13B2.Dyadic.InternalTree.Loom.RankSets
