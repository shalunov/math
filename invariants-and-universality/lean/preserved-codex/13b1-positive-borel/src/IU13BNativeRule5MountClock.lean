import IU13BNativeRule5MountNarrow
import IU13BNativeRule5MountBook
import OmegaPair16410
import Iteration16410
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU13B2.Dyadic.InternalTree.Loom

namespace IU13B2.Dyadic.InternalTree.Loom
theorem gstar_history_stock (M : ZFCModel.{0}) (A : M.obj) :
    ∃ H, ∀ p, M.mem p H ↔ ∃ n h, M.mem n M.omega ∧ M.Map h n A ∧ p = M.ordered n h := by
  obtain ⟨H,_,_,_,hs,_⟩ := gstar_history_rows M A
  exact ⟨H,hs⟩
end IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

private theorem nat_mem_trans {a b c : M.obj} (hc : M.mem c M.omega)
    (ab : M.mem a b) (bc : M.mem b c) : M.mem a c :=
  M.omega_ord.2.1 _ hc _ bc _ ab

end IU13B1.NativeGstar

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

theorem gstar_binary_clock (M : ZFCModel.{0}) : ∃ d, GStarBinaryClock M d := by
  have zero := M.laws.infinity.1.1
  have succ := M.laws.infinity.1.2
  obtain ⟨R,hR⟩ := M.relate M.omega M.omega (M.env M.empty)
    (fun s => ∃ a, a = M.succ (s 0) ∧ s 1 = M.succ a) (by sets16410)
  obtain ⟨step,ms,ss⟩ := select hR (fun n hn =>
    ⟨_,succ _ (succ _ hn),_,rfl,rfl⟩)
  have step_eq (n) (hn : M.mem n M.omega) :
      M.app step n = M.succ (M.succ n) := by
    obtain ⟨_,rfl,eq⟩ := ss n hn
    exact eq
  obtain ⟨d,md,rd⟩ := M.iterate ms zero
  have base := map_at md rd.1
  have shift (n) (hn : M.mem n M.omega) :
      M.app d (M.succ n) = M.succ (M.succ (M.app d n)) :=
    (M.run_eval ms md rd n hn).trans (step_eq _ (md.2 _ hn).1)
  have advance (n) (hn : M.mem n M.omega) : M.mem (M.app d n) (M.app d (M.succ n)) := by
    rw [shift n hn]
    exact (M.mem_succ _ _).mpr (.inl ((M.mem_succ _ _).mpr (.inr rfl)))
  let Bound (j : M.obj) :=
    ∀ i a b x, M.atPair d i a → M.atPair d j b → x = M.succ a → M.mem i j → M.mem x b
  have bounded : ∀ j, M.mem j M.omega → Bound j := by
    refine M.induct (M.env d)
      (fun s => ∀ i a b x, M.atPair (s 1) i a → M.atPair (s 1) (s 0) b →
        x = M.succ a → M.mem i (s 0) → M.mem x b) (by sets16410) ?_ ?_
    · change Bound M.empty
      exact fun _ _ _ _ _ _ _ h => (M.laws.empty_spec _ h).elim
    · intro j hj ih
      change Bound j at ih
      change Bound (M.succ j)
      rintro i a b x h₁ h₂ rfl ij
      rw [← map_at md h₂]
      rcases (M.mem_succ _ _).mp ij with earlier|rfl
      · exact nat_mem_trans ((md.2 _ (succ _ hj)).1)
          (ih i a (M.app d j) _ h₁ (md.2 _ hj).2 rfl earlier) (advance _ hj)
      · rw [← map_at md h₁,shift i hj]
        exact (M.mem_succ _ _).mpr (.inr rfl)
  let Cover (k : M.obj) :=
    ∃ n a b, M.mem n M.omega ∧ M.atPair d n a ∧ b = M.succ a ∧
      (k = a ∨ k = b)
  have cover : ∀ k, M.mem k M.omega → Cover k := by
    refine M.induct (push d (M.env M.omega))
      (fun s => ∃ n a b, M.mem n (s 2) ∧ M.atPair (s 1) n a ∧
        b = M.succ a ∧ (s 0 = a ∨ s 0 = b))
      (by sets16410) ?_ ?_
    · exact ⟨M.empty,_,_,zero,(md.2 _ zero).2,rfl,.inl base.symm⟩
    · intro k hk h
      change Cover k at h
      change Cover (M.succ k)
      obtain ⟨n,a,b,hn,ha,rfl,idx⟩ := h
      rcases idx with rfl|rfl
      · exact ⟨n,_,_,hn,ha,rfl,.inr rfl⟩
      · have e := (shift n hn).trans (congrArg M.succ (congrArg M.succ (map_at md ha)))
        exact ⟨M.succ n,_,_,succ _ hn,(md.2 _ (succ _ hn)).2,rfl,.inl e.symm⟩
  refine ⟨d,md,base,shift,?_,?_⟩
  · intro i j hi hj ij
    exact bounded j hj i _ _ _ (md.2 _ hi).2 (md.2 _ hj).2 rfl ij
  · intro k hk
    obtain ⟨n,a,b,hn,ha,rfl,h⟩ := cover k hk
    exact ⟨n,hn,(map_at md ha).symm ▸ h⟩

end IU13B1.NativeGstar

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

theorem actual_clocked_length {T L D : M.obj}
    (lm : M.Map L T M.omega) (dm : M.Map D M.omega M.omega) :
    ∃ K, M.Map K T M.omega ∧
      ∀ p, M.mem p T → M.app K p = M.app D (M.app L p) := by
  obtain ⟨K,r⟩ := M.relate T M.omega (push L (M.env D))
    (fun s => ∃ n, M.atPair (s 2) (s 0) n ∧ M.atPair (s 3) n (s 1)) (by sets16410)
  change M.Rel T M.omega K (fun p k => ∃ n, M.atPair L p n ∧ M.atPair D n k) at r
  obtain ⟨km,kr⟩ := r.map (by
    intro p hp
    have l := lm.2 _ hp
    have d := dm.2 _ l.1
    exact ⟨_,d.1,⟨_,l.2,d.2⟩,
      fun q _ ⟨n,nl,dq⟩ => (map_at dm dq).symm.trans (congrArg (M.app D) (map_at lm nl).symm)⟩)
  refine ⟨K,km,?_⟩
  intro p hp
  obtain ⟨n,nl,dk⟩ := kr _ hp
  exact (map_at dm dk).symm.trans (congrArg (M.app D) (map_at lm nl).symm)

end IU13B1.NativeGstar

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

theorem packed_length_exact (n l r z a p g : M.obj) :
    PackedLength M (PackNode M n l r z a p g) n := ⟨_,_,_,_,_,rfl,rfl,rfl⟩

end IU13B1.NativeProjection

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

theorem packed_length_unique {v n m : M.obj}
    (a : PackedLength M v n) (b : PackedLength M v m) : n = m := by
  obtain ⟨u,k,s,t,p,rfl,rfl,rfl⟩ := a
  obtain ⟨u,k',s,t',p',e,es,ep⟩ := b
  have i := (ordered_inj (M := M) e).1
  rw [←i] at es
  have j := (ordered_inj (M := M) es).1
  rw [←j] at ep
  exact (ordered_inj (M := M) ep).1

end IU13B1.NativeProjection

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

theorem actual_packed_length {π C T : M.obj} (h : PackedGameTree M π C T) :
    ∃ L, M.Rel T M.omega L (PackedLength M) ∧ M.Map L T M.omega := by
  obtain ⟨L,r⟩ := M.relate T M.omega (M.env T)
    (fun s => PackedLength M (s 0) (s 1)) (by unfold PackedLength; sets16410)
  change M.Rel T M.omega L (PackedLength M) at r
  refine ⟨L,r,(r.map ?_).1⟩
  intro v hv
  obtain ⟨n,l,r,z,a,p,g,rfl,nw,_⟩ := (h _).mp hv
  exact ⟨n,nw,packed_length_exact _ _ _ _ _ _ _,fun m _ p =>
    packed_length_unique p (packed_length_exact _ _ _ _ _ _ _)⟩

end IU13B1.NativeProjection

namespace IU13B1.NativeProjection
variable {M : ZFCModel.{0}}

theorem actual_vacuous_nodes (M : ZFCModel.{0}) (T L : M.obj) :
    ∃ S, ∀ p, M.mem p S ↔ VacuousNode M T L p := by
  obtain ⟨A,aw⟩ := gstar_history_stock M M.omega
  obtain ⟨K,k⟩ := M.cartesian T A
  obtain ⟨S,s⟩ := M.cut K (push A (M.env L))
    (fun s => ∃ v n a b, s 0 = M.ordered v b ∧ b = M.ordered n a ∧ M.mem b (s 1) ∧
      M.atPair (s 2) v n) (by sets16410)
  refine ⟨S,fun p => (s _).trans ⟨?_,?_⟩⟩
  · rintro ⟨kp,v,n,a,_,eq,rfl,bc,vl⟩
    obtain ⟨v',u,vt,_,e⟩ := (k _).mp kp
    have e₁ := (ordered_inj (M := M) (eq.symm.trans e)).1
    obtain ⟨n',b,nw,bm,bn⟩ := (aw _).mp bc
    obtain ⟨e₂,e₃⟩ := ordered_inj (M := M) bn
    subst v' n' b
    exact ⟨v,n,a,eq,vt,nw,vl,bm⟩
  · rintro ⟨v,n,a,rfl,vt,nw,vl,am⟩
    have ah := (aw _).mpr ⟨n,a,nw,am,rfl⟩
    exact ⟨(k _).mpr ⟨v,_,vt,ah,rfl⟩,v,n,a,_,rfl,rfl,ah,vl⟩

end IU13B1.NativeProjection


namespace IU13B1.NativeGstar.Rule5Mount
open IU13B1.NativeProjection

theorem packed_clock_and_tree {V : ZFCModel.{0}} {π C T : V.obj} (pt : PackedGameTree V π C T) :
    ∃ Clock L K Tree, GStarBinaryClock V Clock ∧
      V.Rel T V.omega L (PackedLength V) ∧ V.Map L T V.omega ∧ V.Map K T V.omega ∧
      (∀ v, V.mem v T → V.app K v = V.app Clock (V.app L v)) ∧
      ∀ p, V.mem p Tree ↔ VacuousNode V T K p := by
  obtain ⟨D,clk⟩ := gstar_binary_clock V
  obtain ⟨L,lr,lm⟩ := actual_packed_length pt
  obtain ⟨K,km,clock⟩ := actual_clocked_length lm clk.1
  obtain ⟨Tree,padded⟩ := actual_vacuous_nodes V T K
  exact ⟨D,L,K,Tree,clk,lr,lm,km,clock,padded⟩

end IU13B1.NativeGstar.Rule5Mount
