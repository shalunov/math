import IU13BRankClockPack
import IU13BNativeRankClockSlotFamily

set_option autoImplicit false
set_option warningAsError true

namespace IU13B1.RankClock.Native
open IU16410 IU16410.ZFCModel IU13B1.RankClock IU13B1.Projection IU13B1.Towers
open IU13B1.Views IU13B1.Large IU13B1.Clock IU13B.ModelBT.Wadge.Safety

variable {M : ZFCModel.{0}} {b w D κ x e u v h : M.obj}

/-- The inverse tables refer to the literal rows of the original clock
path b. For every stage the same pair read gives the original event,
the rising row and layout, and the inverse rank-index readout. -/
def PackedSlots (M : ZFCModel.{0}) (b w κ x e u v h : M.obj) :=
  ∃ C P R F, M.Product M.omega κ C ∧ M.Map R M.omega (M.power C) ∧
    M.Product M.omega M.omega P ∧ M.Map F M.omega (M.power P) ∧
    (∀ n, M.mem n M.omega →
      ∃ z, M.app b (M.succ n) = M.ordered z (M.app R n) ∧
        View M (M.succ n) (M.succ n) x e u v z ∧
        M.mem (M.app b (M.succ n)) (M.app h z) ∧
        Rising M (M.app R n) (M.succ n) κ ∧ Layout M M.empty (M.app R n) n w ∧
        SlotMap M (M.app R n) n w (M.app F n) ∧ Change M (M.app R n) (M.app F n) w) ∧
    ∀ n m k, M.mem n M.omega → M.mem m M.omega → M.mem k n → M.mem k m →
      M.app (M.app R n) (M.app (M.app F n) k) = M.app (M.app R m) (M.app (M.app F m) k)

theorem aligned_packed_slots (mw : M.Map w M.omega κ)
    (aligned : Clock.Aligned M D κ x e u v h b) (stores : Stores M b w) :
    PackedSlots M b w κ x e u v h := by
  obtain ⟨C,cp⟩ := M.cartesian M.omega κ
  obtain ⟨_,rel⟩ := M.relate M.omega (M.power C) (M.env b)
    (fun u => ∃ m p z, m = M.succ (u 0) ∧ M.atPair (u 2) m p ∧ p = M.ordered z (u 1))
    (by sets16410)
  change M.Rel M.omega (M.power C) _ (fun n s =>
    ∃ m p z, m = M.succ n ∧ M.atPair b m p ∧ p = M.ordered z s) at rel
  obtain ⟨R,rm,rpair⟩ := select rel (by
    intro n hn
    have sn := M.laws.infinity.1.2 _ hn
    obtain ⟨z,s,_,rs,eq,_⟩ := aligned.2 _ sn
    have inc : M.mem s (M.power C) := (M.laws.power_spec _ _).mpr (by
      intro p hp
      obtain ⟨i,hi,pair⟩ := rs.1.1 _ hp
      exact (cp _).mpr ⟨i,_,M.omega_ord.1 _ sn _ hi,(rs.1.2 _ hi).1,pair⟩)
    exact ⟨s,inc,_,_,z,rfl,(aligned.1.2 _ sn).2,eq⟩)
  have rows (n : M.obj) (hn : M.mem n M.omega) :
      ∃ z, M.app b (M.succ n) = M.ordered z (M.app R n) ∧
        View M (M.succ n) (M.succ n) x e u v z ∧
        M.mem (M.app b (M.succ n)) (M.app h z) ∧
        Rising M (M.app R n) (M.succ n) κ ∧ Layout M M.empty (M.app R n) n w := by
    have sn := M.laws.infinity.1.2 _ hn
    obtain ⟨m,p,z,rfl,rz,rfl⟩ := rpair n hn
    have eq := map_at aligned.1 rz
    obtain ⟨za,sa,vw,rs,eqa,ev⟩ := aligned.2 _ sn
    obtain ⟨zs,ss,eqs,ls⟩ := stores _ hn
    have va := ordered_inj (eqa.symm.trans eq)
    have vs := ordered_inj (eqs.symm.trans eq)
    exact ⟨z,eq,va.1 ▸ vw,va.1 ▸ ev,va.2 ▸ rs,vs.2 ▸ ls⟩
  obtain ⟨_,idrel⟩ := M.relate M.omega M.omega (M.env M.empty) (fun u => u 0 = u 1)
    (by sets16410)
  change M.Rel M.omega M.omega _ (fun i j => i = j) at idrel
  obtain ⟨N,nm,ni⟩ := select idrel (fun i hi => ⟨i,hi,rfl⟩)
  have ris (n : M.obj) (hn : M.mem n M.omega) : Rising M (M.app R n) (M.succ (M.app N n)) κ := by
    obtain ⟨_,_,_,_,r,_⟩ := rows n hn
    rw [←ni n hn]
    exact r
  have lay (n : M.obj) (hn : M.mem n M.omega) : Layout M M.empty (M.app R n) (M.app N n) w := by
    obtain ⟨_,_,_,_,_,l⟩ := rows n hn
    rw [←ni n hn]
    exact l
  obtain ⟨P,F,pp,fm,lookup,coherence⟩ := actual_clock_slot_family mw rm nm ris lay
  refine ⟨C,P,R,F,cp,rm,pp,fm,fun n hn => ?_,fun n m k hn hm kn km => ?_⟩
  · obtain ⟨z,bp,vw,ev,r,l⟩ := rows n hn
    obtain ⟨look,ch⟩ := lookup n hn
    rw [←ni n hn] at look
    exact ⟨z,bp,vw,ev,r,l,look,ch⟩
  · exact coherence n m k hn hm (ni n hn ▸ kn) (ni m hm ▸ km)

variable {μ T Q X f g : M.obj}

theorem pack_with_slots (B : Bundle M κ μ T Q D h) (c : M.Card κ)
    (ultra : Ultra M κ μ) (omega : M.mem M.omega κ)
    (su : M.sub u e) (sv : M.sub v e)
    {H : M.obj} (mh : M.Map H T (M.power D)) (hx : M.mem X μ)
    (good : ∀ i, M.mem i M.omega → Success M H x e u v i X)
    (mf : M.Map f M.omega M.omega) (mg : M.Map g M.omega κ) (inj : M.InjOn g M.omega) :
    ∃ a b l w, Rising M l κ X ∧ M.Map w M.omega X ∧ Change M l g w ∧ Stores M b w ∧
      Rising M a κ X ∧ Clock.Aligned M D κ x e u v H b ∧
      (∀ i, M.mem i M.omega → M.mem M.empty i →
        Reading M M.empty (M.app b i) (M.app a (M.app f i))) ∧
      PackedSlots M b w κ x e u v H := by
  obtain ⟨a,b,l,w,rl,mw,cw,stores,ra,aligned,reads⟩ :=
    pack B c ultra omega su sv mh hx good mf mg inj
  exact ⟨a,b,l,w,rl,mw,cw,stores,ra,aligned,reads,
    aligned_packed_slots (widen mw (ultra.sets _ hx)) aligned stores⟩

end IU13B1.RankClock.Native
