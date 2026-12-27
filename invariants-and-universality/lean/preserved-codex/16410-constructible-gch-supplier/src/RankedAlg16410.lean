import SmallSeq16410

/-! Internal derivations for the assignment algebra.
A certificate is a relation, so that merging two derivations requires
neither a recoding of names nor an external recursion on the model's ω. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5200000
noncomputable section
namespace IU16410.Construct.Readback
open ZFCModel Stage
variable {M : ZFCModel.{0}} {D : M.obj → Prop} {A S f g i j n t r : M.obj}

def Ranked (M : ZFCModel.{0}) (A S f : M.obj) :=
  ∀ n, M.mem n M.omega → ∀ t, M.atPair f n t →
    t=M.empty ∨
    (∃ u, M.mem u (terms M A) ∧ ∃ v, M.mem v (terms M A) ∧
      (t=atom M true S u v ∨ t=atom M false S u v)) ∨
    (∃ i, M.mem i n ∧ ∃ u, M.atPair f i u ∧ ∃ j, M.mem j n ∧
      ∃ v, M.atPair f j v ∧ t=imp M S u v) ∨
    (∃ i, M.mem i n ∧ ∃ u, M.atPair f i u ∧ t=quant M S u u)

def Derived (M : ZFCModel.{0}) (D : M.obj → Prop) (A S r : M.obj) :=
  ∃ f, D f ∧ Ranked M A S f ∧ ∃ n, M.mem n M.omega ∧ M.atPair f n r

theorem derived_mem (d : Derived M D A S r) : M.mem r (alg M A S) := by
  obtain ⟨f,_,k,n,w,e⟩ := d
  have h : ∀ i, M.mem i M.omega → ∀ x, M.atPair f i x → M.mem x (alg M A S) := by
    refine induct (fun i => ∀ x, M.atPair f i x → M.mem x (alg M A S))
      (by stage16410) M.omega_ord.1 ?_
    intro i hi ih x hx
    rcases k i hi x hx with z|⟨u,p,v,q,a|a⟩|⟨l,hl,u,p,j,hj,v,q,b⟩|⟨l,hl,u,p,c⟩
    · rw [z]; exact empty_mem M A S
    · rw [a]; exact atom_mem _ _ p q
    · rw [a]; exact atom_mem _ _ p q
    · rw [b]; exact imp_mem (ih l hl u p) (ih j hj v q)
    rw [c]; exact quant_mem (ih l hl u p)
  exact h _ w _ e

theorem derived_df (M : ZFCModel.{0}) (A S : M.obj) :
    DP (singleC M) (Derived M (InL M) A S) := by
  unfold Derived Ranked
  apply DP.some;apply DP.both (inL_df (DF.here _));apply DP.both
  · with_reducible repeat first
    | apply DP.every | apply DP.some | apply DP.either | apply DP.both | apply DP.imp
    | apply DP.atPair | apply DP.mem | apply DP.eq | apply atom_df | apply imp_df
    | apply quant_df | apply DF.here | apply DF.const | apply DF.here1 | apply DF.here2
    | apply DF.here4 | apply DF.here6
  stage16410

namespace Ranked

def Ready (M : ZFCModel.{0}) (A S f n t : M.obj) :=
    t=M.empty ∨
    (∃ u, M.mem u (terms M A) ∧ ∃ v, M.mem v (terms M A) ∧
      (t=atom M true S u v ∨ t=atom M false S u v)) ∨
    (∃ i, M.mem i n ∧ ∃ u, M.atPair f i u ∧ ∃ j, M.mem j n ∧
      ∃ v, M.atPair f j v ∧ t=imp M S u v) ∨
    (∃ i, M.mem i n ∧ ∃ u, M.atPair f i u ∧ t=quant M S u u)

theorem Ready.mono (b : Ready M A S f n t) (s : M.sub f g) : Ready M A S g n t := by
  rcases b with h|h|⟨i,p,u,q,j,r,v,w,e⟩|⟨i,p,u,q,e⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨i,p,u,s _ q,j,r,v,s _ w,e⟩))
  exact .inr (.inr (.inr ⟨i,p,u,s _ q,e⟩))

theorem combine (a : Ranked M A S f) (b : Ranked M A S g) :
    Ranked M A S (join M f g) := by
  intro i hi t e
  rcases (join_iff M f g _).mp e with p|p
  · exact Ready.mono (a i hi t p) (fun _ w => (join_iff M _ _ _).mpr (.inl w))
  exact Ready.mono (b i hi t p) (fun _ w => (join_iff M _ _ _).mpr (.inr w))

theorem add (a : Ranked M A S f) (hf : InL M f) (hn : M.mem n M.omega)
    (ht : InL M t) (d : Ready M A S f n t) : Derived M (InL M) A S t := by
  have p : InL M (M.ordered n t) :=
    (Test.ordPair M ⟨n,inL_down (omegaL M).2 hn⟩ ⟨t,ht⟩).2
  let g := M.singleton (M.ordered n t)
  have s : M.sub f (join M f g) := fun _ w => (join_iff M _ _ _).mpr (.inl w)
  refine ⟨join M f g,inL_union (inL_pair hf (inL_pair p p)),?_,n,hn,
    (join_iff M _ _ _).mpr (.inr ((M.singleton_iff_mem _ _).mpr rfl))⟩
  intro i hi u e
  rcases (join_iff M f g _).mp e with w|w
  · exact Ready.mono (a i hi u w) s
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((M.singleton_iff_mem _ _).mp w)
  exact d.mono s

theorem start (ht : InL M t) (d : Ready M A S M.empty M.empty t) :
    Derived M (InL M) A S t :=
  add (fun _ _ _ e => (M.laws.empty_spec _ e).elim)
    (inL_empty M) M.laws.infinity.1.1 ht d

theorem output (d : Derived M (InL M) A S t) : InL M t := by
  obtain ⟨_,w,_,_,_,m⟩ := d
  exact inL_down (inL_down (inL_down w m) ((M.laws.pair_spec _ _ _).mpr (.inr rfl)))
    ((M.laws.pair_spec _ _ _).mpr (.inr rfl))

end Ranked

theorem mem_derived
    (base : ∀ w u v, M.mem u (terms M A) → M.mem v (terms M A) →
      InL M (atom M w S u v))
    (impL : ∀ u v, InL M u → InL M v → InL M (imp M S u v))
    (quantL : ∀ u, InL M u → InL M (quant M S u u))
    (h : M.mem r (alg M A S)) : Derived M (InL M) A S r := by
  refine Thin.alg_induct (derived_df M A S) (Ranked.start (inL_empty M) (.inl rfl))
    ?_ ?_ ?_ h
  · intro w u v hu hv
    refine Ranked.start (base w u v hu hv) (.inr (.inl ⟨u,hu,v,hv,?_⟩))
    cases w
    · exact .inr rfl
    exact .inl rfl
  · intro u v a b
    have k := impL u v (Ranked.output a) (Ranked.output b)
    obtain ⟨f,hf,p,i,hi,m⟩ := a
    obtain ⟨g,hg,q,j,hj,l⟩ := b
    let I : M.N := ⟨i,hi⟩
    let J : M.N := ⟨j,hj⟩
    let n := (max I J).next
    have im : M.mem i n.val := N.lt_next_iff.mpr (le_max_left I J)
    have jm : M.mem j n.val := N.lt_next_iff.mpr (le_max_right I J)
    exact (p.combine q).add (inL_union (inL_pair hf hg)) n.nat k
      (.inr (.inr (.inl ⟨i,im,u,(join_iff M _ _ _).mpr (.inl m),j,jm,v,
        (join_iff M _ _ _).mpr (.inr l),rfl⟩)))
  intro u a
  have k := quantL u (Ranked.output a)
  obtain ⟨f,hf,p,i,hi,m⟩ := a
  exact p.add hf (M.laws.infinity.1.2 _ hi) k
    (.inr (.inr (.inr ⟨i,(M.mem_succ _ _).mpr (.inr rfl),u,m,rfl⟩)))

end IU16410.Construct.Readback
