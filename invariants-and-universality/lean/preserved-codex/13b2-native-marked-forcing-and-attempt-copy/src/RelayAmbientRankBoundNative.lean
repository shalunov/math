import RelayAttemptRankingNative
import RelayReachabilityGlobalNative
import WeftElementary

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU16410.CohenRealization IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom

variable {M : ZFCModel.{0}}

def InSomeLevel (M : ZFCModel.{0}) (x a : M.obj) :=
  M.Ordinal a ∧ ∃ H A, CodeLevels M a H ∧ M.atPair H a A ∧ M.mem x A

private theorem inSomeLevelD (M : ZFCModel.{0}) (x a : Nat) :
    M.D (fun q => InSomeLevel M (q x) (q a)) := by
  unfold InSomeLevel CodeLevels IsNext Sets.Ordinal Sets.isTrans
  sets16410

private theorem actual_level_iff {x a : M.obj} {H : M.obj}
    (o : M.Ordinal a) (h : levels M a H) : InSomeLevel M x a ↔ M.mem x (M.app H a) := by
  obtain ⟨B,hm⟩ := h.1
  constructor
  · rintro ⟨_,G,A,g,ga,xa⟩
    have gg := (levels_code o).mp g
    obtain ⟨D,gm⟩ := gg.1
    rw [← map_at gm ga] at xa
    exact (h.agree gg o (at_top _ _) (at_top _ _)).symm ▸ xa
  · intro m
    exact ⟨o,_,_,(levels_code o).mpr h,(hm.2 _ (at_top _ _)).2,m⟩

def FirstSomeLevel (M : ZFCModel.{0}) (x a : M.obj) :=
  InSomeLevel M x a ∧ ∀ b, M.mem b a → ¬ InSomeLevel M x b

private theorem firstSomeLevelD (M : ZFCModel.{0}) (x a : Nat) :
    M.D (fun q => FirstSomeLevel M (q x) (q a)) := by
  unfold FirstSomeLevel
  apply D.both (inSomeLevelD M _ _)
  apply D.every
  apply D.imp
  · sets16410
  · exact D.neg (inSomeLevelD M _ _)

private theorem some_level_least {x : M.obj} {a : M.obj} (r : InSomeLevel M x a) :
    ∃ i, FirstSomeLevel M x i := by
  obtain ⟨D,dd⟩ := M.cut (M.succ a) (M.env x)
    (fun q => InSomeLevel M (q 1) (q 0)) (inSomeLevelD M 1 0)
  change ∀ i, M.mem i D ↔ M.mem i (M.succ a) ∧ InSomeLevel M x i at dd
  obtain ⟨i,ii,imin⟩ := M.laws.foundation _ (nonempty_set ((dd _).mpr ⟨at_top _ _,r⟩))
  obtain ⟨ia,ih⟩ := (dd _).mp ii
  exact ⟨i,ih,fun b bi br => imin _ bi ((dd _).mpr ⟨below_top (below_le r.1 ia bi),br⟩)⟩

private theorem first_some_level_unique {x a b : M.obj} (ra : FirstSomeLevel M x a)
    (rb : FirstSomeLevel M x b) : a = b := by
  rcases ord_trichotomy_native ra.1.1 rb.1.1 with e|ab|ba
  · exact e
  · exact (rb.2 _ ab ra.1).elim
  · exact (ra.2 _ ba rb.1).elim

private theorem actual_members_bounded {x : M.obj}
    (members : ∀ y, M.mem y x → ∃ a, InSomeLevel M y a) : ∃ a, InSomeLevel M x a := by
  obtain ⟨φ,sem⟩ := firstSomeLevelD M 1 0
  have s y a : φ.holds M.mem (push a (push y (M.env x))) ↔ FirstSomeLevel M y a := sem _
  obtain ⟨B,b⟩ := M.laws.replacement φ (M.env x) x (by
    intro y yx
    obtain ⟨a,ha⟩ := members _ yx
    obtain ⟨i,hi⟩ := some_level_least ha
    exact ⟨i,(s _ _).mpr hi,fun j jj => first_some_level_unique ((s _ _).mp jj) hi⟩)
  have od : ∀ a, M.mem a B → M.Ordinal a := by
    intro a ab
    obtain ⟨y,_,ya⟩ := (b _).mp ab
    exact ((s _ _).mp ya).1.1
  let t := M.sUnion B
  have ot := union_ordinals_native od
  have ts := ordinal_succ_native ot
  obtain ⟨H,h⟩ := levels.exists_of_ordinal ts
  refine ⟨M.succ t,(actual_level_iff ts h).mpr ((h.2 _ (at_top _ _) _).mpr ⟨t,at_top _ _,?_⟩)⟩
  intro y yx
  obtain ⟨a,ya⟩ := members y yx
  obtain ⟨i,hi⟩ := some_level_least ya
  have ib := (b i).mpr ⟨y,yx,(s _ _).mpr hi⟩
  have sub : M.sub i t := fun j ji => (M.laws.union_spec _ _).mpr ⟨i,ib,ji⟩
  have top : M.mem i (M.succ t) := by
    rcases ord_compare (od _ ib) ot with rev|lt
    · exact (M.mem_succ _ _).mpr (.inr (M.laws.ext _ _ (fun j => ⟨sub j,rev j⟩)))
    · exact (M.mem_succ _ _).mpr (.inl lt)
  have itop := below_top (below_le ts (at_top _ _) top)
  obtain ⟨F,f⟩ := levels.exists_of_ordinal (od _ ib)
  have ym := (actual_level_iff (od _ ib) f).mp hi.1
  rw [← h.agree f ts itop (at_top _ _)] at ym
  rcases (M.mem_succ _ _).mp top with lt|eq
  · exact h.mono ts (below_top (at_top _ _)) lt _ ym
  · exact eq ▸ ym

theorem actual_set_has_rank (x : M.obj) : ∃ a, InSomeLevel M x a := by
  obtain ⟨C,c,xC⟩ := ground_transitive_cover M x
  by_contra bad
  obtain ⟨D,dd⟩ := M.cut C (M.env C)
    (fun q => ¬ ∃ a, InSomeLevel M (q 0) a) (D.neg (D.some (inSomeLevelD M 1 0)))
  change ∀ z, M.mem z D ↔ M.mem z C ∧ ¬ ∃ a, InSomeLevel M z a at dd
  obtain ⟨z,zd,zmin⟩ := M.laws.foundation _ (nonempty_set ((dd _).mpr ⟨xC,bad⟩))
  obtain ⟨zc,nr⟩ := (dd _).mp zd
  apply nr
  apply actual_members_bounded
  intro y yz
  by_contra yn
  exact zmin _ yz ((dd _).mpr ⟨c _ zc _ yz,yn⟩)

/-- An actual ordinal-valued rank on a tree lacking model-internal infinite
branches. The containing rank level is derived, not a premise. -/
theorem ranked_attempt_tree {R μ : M.obj}
    (noBranch : ¬ ∃ s, M.Map s M.omega R ∧
      ∀ n, M.mem n M.omega → M.atPair μ (M.app s (M.succ n)) (M.app s n)) :
    ∃ θ f, M.Ordinal θ ∧ M.Map f R θ ∧
      ∀ x y, M.mem x R → M.mem y R → M.atPair μ x y →
        M.mem (M.app f x) (M.app f y) := by
  have wf : InternallyWellFounded M R μ := by
    by_contra bad
    obtain ⟨B,s,sb,sm,step⟩ := internal_descending_sequence bad
    exact noBranch ⟨s,⟨sm.1,fun n nn => ⟨sb _ (sm.2 _ nn).1,(sm.2 _ nn).2⟩⟩,step⟩
  obtain ⟨T,G,c,_⟩ := actual_internal_collapse_total wf
  obtain ⟨θ,bound⟩ := actual_set_has_rank T
  obtain ⟨H,h⟩ := levels.exists_of_ordinal bound.1
  have rt := (actual_level_iff bound.1 h).mp bound
  obtain ⟨f,fm,s⟩ := ranked_attempt_collapse bound.1 h c
    (h.trans bound.1 (at_top _ _) _ rt)
  exact ⟨_,f,ordinal_succ_native bound.1,fm,s⟩

end IU13B2.Dyadic.InternalTree.Loom
