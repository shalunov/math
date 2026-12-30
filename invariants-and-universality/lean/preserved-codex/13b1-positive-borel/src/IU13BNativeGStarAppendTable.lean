import IU13BNativeRule5PacketStock
import RelayGStarAppendNative
import ContinuumSize16410

set_option autoImplicit false
set_option warningAsError true

open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom

namespace IU13B1.NativeGstar
variable {M : ZFCModel.{0}}

def AppendPacket (M : ZFCModel.{0}) (L W a y : M.obj) : Prop :=
  ∃ p b n h k t, a = M.ordered p b ∧ M.atPair L p n ∧ M.atPair W p h ∧
    y = M.ordered t k ∧ (∀ i, M.mem i t ↔ M.mem i n ∨ i = n) ∧ (∀ j, M.mem j h → M.mem j k) ∧ M.atPair k n b

theorem actual_history_append_table (M : ZFCModel.{0}) (A : M.obj) :
    ∃ H X L W J R,
      (∀ p, M.mem p H ↔ ∃ n h, M.mem n M.omega ∧ M.Map h n A ∧ p = M.ordered n h) ∧
      M.Map L H M.omega ∧ M.Map W H X ∧ M.Product H A J ∧ M.Map R J H ∧
      M.Rel J H R (AppendPacket M L W) ∧
      ∀ p b, M.mem p H → M.mem b A →
        let q := M.app R (M.ordered p b)
        M.app L q = M.succ (M.app L p) ∧
        M.sub (M.app W p) (M.app W q) ∧ M.app (M.app W q) (M.app L p) = b := by
  obtain ⟨H,X,L,W,hs,lm,wm,stock⟩ := gstar_history_rows M A
  obtain ⟨J,prod⟩ := M.cartesian H A
  obtain ⟨R,rel⟩ := M.relate J H (push L (M.env W))
    (fun e => AppendPacket M (e 2) (e 3) (e 0) (e 1))
    (by unfold AppendPacket; sets16410)
  change M.Rel J H R (AppendPacket M L W) at rel
  have identify {q n k : M.obj} (hq : M.mem q H) (eq : q = M.ordered n k) :
      M.app L q = n ∧ M.app W q = k :=
    ordered_inj ((stock _ hq).2.symm.trans eq)
  have rm : M.Map R J H := (rel.map (by
    intro a ha
    obtain ⟨p,b,hp,hb,rfl⟩ := (prod _).mp ha
    let n := M.app L p
    let h := M.app W p
    have hn : M.mem n M.omega := (lm.2 _ hp).1
    have hm : M.Map h n A := (stock _ hp).1
    obtain ⟨k,km,kb,old⟩ := gstar_append hm hb
    have sh : M.sub h k := by
      intro z hz
      obtain ⟨i,hi,rfl⟩ := hm.1 _ hz
      rw [←old _ hi]
      exact (km.2 _ ((M.mem_succ _ _).mpr (.inl hi))).2
    refine ⟨M.ordered (M.succ n) k,(hs _).mpr ⟨_,_,M.laws.infinity.1.2 _ hn,km,rfl⟩,
      ⟨p,b,n,h,k,M.succ n,rfl,(lm.2 _ hp).2,(wm.2 _ hp).2,rfl,(fun i => M.mem_succ _ i),sh,kb ▸ (km.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2⟩,?_⟩
    rintro q hq ⟨p',b',n',h',k',t,pq,ln,wh,eq,ts,sk,eb⟩
    have te : t = M.succ n' := M.laws.ext _ _ fun i => (ts i).trans (M.mem_succ _ _).symm
    subst t
    obtain ⟨ep,eb'⟩ := ordered_inj pq
    subst p' b'
    have en := map_at lm ln
    have eh := map_at wm wh
    change n = n' at en
    change h = h' at eh
    subst n' h'
    obtain ⟨nq,wq⟩ := identify hq eq
    have k'm := (stock _ hq).1
    rw [nq,wq] at k'm
    have same : k' = k := M.map_ext k'm km (by
      intro i hi
      rcases (M.mem_succ _ _).mp hi with lt|rfl
      · exact (map_at k'm (sk _ (hm.2 _ lt).2)).trans (old _ lt).symm
      · exact (map_at k'm eb).trans kb.symm)
    exact eq.trans (congrArg (M.ordered (M.succ n)) same))).1
  refine ⟨H,X,L,W,J,R,hs,lm,wm,prod,rm,rel,?_⟩
  intro p b hp hb q
  have hj := (prod (M.ordered p b)).mpr ⟨p,b,hp,hb,rfl⟩
  have hq : M.mem q H := (rm.2 _ hj).1
  obtain ⟨p',b',n,h,k,t,pb,ln,wh,eq,ts,sk,eb⟩ :=
    (rel.2 _ _ hj hq).mp (rm.2 _ hj).2
  have te : t = M.succ n := M.laws.ext _ _ fun i => (ts i).trans (M.mem_succ _ _).symm
  subst t
  obtain ⟨ep,ea⟩ := ordered_inj pb
  subst p' b'
  have en := map_at lm ln
  have eh := map_at wm wh
  obtain ⟨lq,wq⟩ := identify hq eq
  refine ⟨lq.trans (congrArg M.succ en.symm),by rwa [eh,wq],?_⟩
  rw [en,wq]
  have k'm := (stock _ hq).1
  rw [lq,wq] at k'm
  exact map_at k'm eb

end IU13B1.NativeGstar
