import RelayLimitDescendingWitnessNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large

namespace IU13B2.Dyadic.InternalTree.Loom

variable {V : ZFCModel.{0}}

private def AdvanceState (V : ZFCModel.{0}) (I p q : V.obj) :=
  ∃ n k n' k' l,
    p = V.ordered n k ∧ q = V.ordered n' k' ∧ IsNext V n n' ∧
    V.atPair I n' l ∧ V.mem k k' ∧ StageLE V l k'

private theorem isNext_eq {i j : V.obj} (r : IsNext V i j) : j = V.succ i :=
  V.laws.ext _ _ (fun _ => (r _).trans (V.mem_succ _ _).symm)

/-- For any actual internal sequence of stage indices there is an
actual strictly increasing receiving-stage sequence above it. This
uses the original model's own omega recursion, not external
cofinality or a list of pointwise external choices. -/
theorem actual_stage_majorant {I : V.obj} (im : V.Map I V.omega V.omega) :
    ∃ K, V.Map K V.omega V.omega ∧
      (∀ i, V.mem i V.omega → StageLE V (V.app I i) (V.app K i)) ∧
      ∀ i, V.mem i V.omega → V.mem (V.app K i) (V.app K (V.succ i)) := by
  obtain ⟨P,p⟩ := V.cartesian V.omega V.omega
  obtain ⟨T,r⟩ := V.relate P P (V.env I)
    (fun s => AdvanceState V (s 2) (s 0) (s 1))
    (by unfold AdvanceState IsNext StageLE; sets16410)
  change V.Rel P P T (AdvanceState V I) at r
  obtain ⟨S,sm,sr⟩ := select r (by
    intro u up
    obtain ⟨n,k,nw,kw,rfl⟩ := (p _).mp up
    have n'w := V.laws.infinity.1.2 _ nw
    have k'w := V.laws.infinity.1.2 _ kw
    have lw := (im.2 _ n'w).1
    obtain ⟨k',bk,up,uu⟩ := stages_have_join k'w lw
    have sk : V.mem k k' := up.elim
      (fun e => e ▸ at_top V k) (fun e => (ord_mem V.omega_ord bk).1 _ e _ (at_top V k))
    exact ⟨_,(p _).mpr ⟨V.succ n,k',n'w,bk,rfl⟩,
      n,k,V.succ n,k',_,rfl,rfl,(fun _ => V.mem_succ _ _),(im.2 _ n'w).2,sk,uu⟩)
  have ew := V.laws.infinity.1.1
  have base : V.mem (V.ordered V.empty (V.app I V.empty)) P :=
    (p _).mpr ⟨_,_,ew,(im.2 _ ew).1,rfl⟩
  obtain ⟨Run,rm,rr⟩ := V.iterate sm base
  have read n (nw : V.mem n V.omega) :
      AdvanceState V I (V.app Run n) (V.app Run (V.succ n)) := by
    rw [V.run_eval sm rm rr n nw]
    exact sr _ (rm.2 _ nw).1
  have runIndex : ∀ n, V.mem n V.omega → ∀ u i k,
      V.atPair Run n u → u = V.ordered i k → i = n := by
    refine V.induct (V.env Run)
      (fun s => ∀ u i k, V.atPair (s 1) (s 0) u → u = V.ordered i k → i = s 0)
      (by sets16410) ?_ ?_
    · intro u i k ru eq
      have e := (map_at rm rr.1).symm.trans (map_at rm ru)
      exact (ordered_inj (M := V) (eq.symm.trans e.symm)).1
    · intro n nw h u i k ru eq
      obtain ⟨j,b,j',b',l,pr,nx,jj,_,_,_⟩ := read _ nw
      have ej := h _ _ _ (rm.2 _ nw).2 pr
      change V.atPair Run (V.succ n) u at ru
      have a := (ordered_inj (M := V) (eq.symm.trans ((map_at rm ru).symm.trans nx))).1
      exact a.trans ((isNext_eq jj).trans (congrArg V.succ ej))
  obtain ⟨K,ℓ⟩ := V.relate V.omega V.omega (V.env Run)
    (fun s => ∃ u, V.atPair (s 2) (s 0) u ∧ u = V.ordered (s 0) (s 1)) (by sets16410)
  change V.Rel V.omega V.omega K (fun n k => ∃ u, V.atPair Run n u ∧ u = V.ordered n k) at ℓ
  obtain ⟨km,kv⟩ := ℓ.map (by
    intro n nw
    obtain ⟨i,k,iw,kw,eq⟩ := (p _).mp (rm.2 _ nw).1
    have e := runIndex _ nw _ _ _ (rm.2 _ nw).2 eq
    subst i
    refine ⟨k,kw,⟨_,(rm.2 _ nw).2,eq⟩,?_⟩
    rintro k' _ ⟨u,ru,eq'⟩
    rw [← map_at rm ru,eq] at eq'
    exact (ordered_inj (M := V) eq').2.symm)
  have state n (nw : V.mem n V.omega) : V.app Run n = V.ordered n (V.app K n) := by
    obtain ⟨u,ru,eq⟩ := kv n nw
    exact (map_at rm ru).trans eq
  have second n (nw : V.mem n V.omega) :
      V.mem (V.app K n) (V.app K (V.succ n)) ∧
      StageLE V (V.app I (V.succ n)) (V.app K (V.succ n)) := by
    obtain ⟨i,k,j,t,l,pi,qj,ij,il,kt,lt⟩ := read n nw
    have n'w := V.laws.infinity.1.2 _ nw
    rw [state _ nw] at pi
    rw [state _ n'w] at qj
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) pi
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) qj
    exact ⟨kt,(map_at im il).symm ▸ lt⟩
  refine ⟨K,km,?_,fun n nw => (second n nw).1⟩
  intro n nw
  rcases IU13B2.Dyadic.InternalTree.Rise.omega_split nw with nz|⟨j,jw,rfl⟩
  · subst n
    have a := (map_at rm rr.1).symm.trans (state _ ew)
    exact .inl (ordered_inj (M := V) a).2
  · exact (second j jw).2

end IU13B2.Dyadic.InternalTree.Loom
