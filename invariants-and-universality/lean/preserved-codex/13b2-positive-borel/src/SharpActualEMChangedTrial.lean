import SharpActualEMFlatTruth
import SharpActualEMFreshGuard
import SharpActualEMRealizationTest
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {A γ k v σ L Y W Q D E T : V.obj} {H : V.obj → Prop}

/-- Orient the single change from truth to failure. The failing trial
in the rank-minimal disagreement can itself be chosen least in Q.
For a membership guard, the slot on the right names a tuple entry. -/
def sharpEMChangedTrial (G : SharpEMDecoder V) (A Y W Q E T : V.obj) : Prop :=
  ∃ i n s t k p d g h z y, V.mem i Y ∧ V.mem n V.omega ∧
    sharpEMFrameLater V W (fun u => V.mem u Y) i n s ∧
    sharpEMFrameLater V W (fun u => V.mem u Y) i n t ∧
    V.mem k n ∧ (V.mem (V.app t k) (V.app s k) ∨ V.mem (V.app s k) (V.app t k)) ∧
    (∀ u, V.mem u n → u ≠ k → V.app s u = V.app t u) ∧
    SharpEMTupleFailure G A W i n s t E T p d g h z ∧
    sharpEMLeastFailure V W Q T d h y ∧ z = y ∧
    y ≠ A ∧ ¬ V.mem y A ∧ ¬ V.mem y i ∧ (∀ u, V.mem u n → V.app t u ≠ y) ∧
    (∀ u, V.mem u V.omega → V.app h u ≠ y) ∧
    ¬ sharpEMNoQuantifier V G.C G.Fl G.Fr G.Bdy d ∧ ¬ sharpEMFlat G p ∧
    ∀ l r, V.mem l G.C → V.mem r G.C → V.atPair G.Fl d l → V.atPair G.Fr d r →
      ¬ V.atPair G.Mk l V.empty ∧
      (∀ u, V.mem u V.omega → V.atPair G.EL l V.empty → ¬ V.atPair G.ER l (V.succ u)) ∧
      ∀ u, V.mem u V.omega → V.atPair G.ML l V.empty → V.atPair G.MR l (V.succ u) →
        V.mem y (V.app h u) ∧ V.Ordinal y ∧
          ∃ j, V.mem j n ∧ V.app t j = V.app h u ∧ V.mem y (V.app t j)

private theorem changedTrialOfFailure (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (cut : sharpEMCutFrame V A v W Q D E T)
    {i n s t u p d g h z : V.obj} (iy : V.mem i Y) (nw : V.mem n V.omega)
    (ls : sharpEMFrameLater V W (fun w => V.mem w Y) i n s)
    (lt : sharpEMFrameLater V W (fun w => V.mem w Y) i n t)
    (un : V.mem u n) (move : V.mem (V.app t u) (V.app s u) ∨ V.mem (V.app s u) (V.app t u))
    (same : ∀ j, V.mem j n → j ≠ u → V.app s j = V.app t j)
    (bad : SharpEMTupleFailure G A W i n s t E T p d g h z) :
    sharpEMChangedTrial G A Y W Q E T := by
  have gm := (sharp_actual_em_cut_stock cut _).mp bad.ge
  have hm := (sharp_actual_em_cut_stock cut _).mp bad.he
  have ord (x) (xy : V.mem x Y) := q.ord xy
  have lv := sharp_actual_em_forcing_tail_limit q.facts.mark q.tail q.hv
  have oi := (ord _ iy).1
  obtain ⟨y,least⟩ := sharp_actual_em_least_failure G cut bad.body hm ⟨z,bad.target,bad.failed⟩
  have absent := fun name => least.2.1 (bad.named _ _ bad.body bad.edge least.1 name)
  have ya : y ≠ A := fun e => absent (.inl e)
  have yi : ¬ V.mem y i := fun e => absent (.inr (.inl e))
  have ym : ¬ V.mem y A := fun e => yi (oi.1 _ (ord _ iy).2.1 _ (q.facts.mark _ e))
  have out (j) (jn : V.mem j n) : V.app t j ≠ y :=
    fun e => absent (.inr (.inr ⟨j,jn,e⟩))
  have fresh (l) (lw : V.mem l V.omega) : V.app h l ≠ y := by
    intro e
    rcases bad.varies _ lw with ⟨eq,fx⟩|⟨j,jn,_,jt⟩
    · have ey := eq.trans e
      exact fx.elim (fun a => ya (ey.symm.trans a)) (fun a => yi (ey ▸ a))
    · exact out j jn (jt.trans e)
  obtain ⟨b,bm,push⟩ := sharp_assignment_push_exists least.1 hm
  have failure : SharpEMTupleFailure G A W i n s t E T p d g h y :=
    ⟨bad.root,bad.body,bad.edge,bad.ge,bad.he,bad.varies,bad.yes,bad.no,bad.before,
      bad.universal,bad.named,least.1,⟨ya,yi,out⟩,fresh,least.2.1,b,
      (sharp_actual_em_cut_stock cut _).mpr bm,push,fun sat => least.2.1 ⟨b,bm,push,sat⟩⟩
  refine ⟨i,n,s,t,u,p,d,g,h,y,y,iy,nw,ls,lt,un,move,same,failure,least,rfl,ya,ym,yi,out,
    fresh,?_,?_,?_⟩
  · intro plain
    have eq := sharp_actual_em_plain_selectors G cut lv q.facts.bound q.facts.mark ord iy
      nw ls lt gm hm bad.varies bad.body plain
    exact (sharp_actual_em_negative_domain G cut bad.root bad.body bad.edge gm).mp
      (eq.mpr ⟨y,least⟩) bad.yes
  · intro flat
    exact bad.no ((sharp_actual_em_flat_truth G cut lv q.facts.bound q.facts.mark ord iy
      nw ls lt gm hm bad.varies flat).mp bad.yes)
  · intro l r lc rc dl dr
    obtain ⟨mark,eq,mem⟩ :=
      sharp_actual_em_fresh_guard G cut hm bad.body least fresh ym l r lc rc dl dr
    refine ⟨mark,eq,?_⟩
    intro a aw ml mr
    have m := mem _ aw ml mr
    rcases bad.varies _ aw with ⟨e,fx⟩|⟨j,jn,_,jt⟩
    · rw [← e] at m
      rcases fx with rfl|mi
      · exact (ym m).elim
      · exact (yi (oi.1 _ mi _ m)).elim
    · have yj : V.mem y (V.app t j) := jt.symm ▸ m
      exact ⟨m,ord_mem (ord _ (lt.2.1 _ jn).1).1 yj,j,jn,jt,yj⟩

/-- For the actual initial word points it suffices to exclude the
oriented least trials, including either direction of the change. -/
theorem SharpEMRealizationTest.changed (q : SharpEMRealizationTest V A γ k v σ L Y H)
    (G : SharpEMDecoder V) (g : sharpEMCutFrame V A v W Q D E T) :
    sharpEMNegativeStep G A W Q T (fun z => V.mem z Y) ↔ ¬ sharpEMChangedTrial G A Y W Q E T := by
  have ord (i) (iy : V.mem i Y) : V.Ordinal i ∧ V.mem γ i := ⟨(q.ord iy).1,(q.ord iy).2.1⟩
  rw [sharp_actual_em_negative_step G g q.facts.bound q.facts.mark ord]
  constructor
  · rintro good ⟨i,n,s,t,_,p,_,a,b,_,_,iy,nw,ls,lt,_,_,_,bad,_⟩
    have am := (sharp_actual_em_cut_stock g _).mp bad.ge
    have bm := (sharp_actual_em_cut_stock g _).mp bad.he
    have pc : V.mem p D := (sharp_actual_em_internal_frame_codes G g.2).symm ▸ bad.root
    exact bad.no ((good i iy n nw s t ls lt a b am bm bad.varies p pc).mp bad.yes)
  · intro none
    apply (sharp_actual_em_tuple_steps q.facts.bound q.facts.mark ord).mpr
    intro i iy n nw s t ls lt u un move same a b am bm ab c cc
    apply Classical.byContradiction
    intro diff
    obtain ⟨p,d,x,y,z,bad|bad⟩ := sharp_actual_em_tuple_failure G g.2 q.facts.bound
      q.facts.mark ord iy nw ls lt am bm ab cc diff
    · exact none (changedTrialOfFailure q G g iy nw ls lt un (.inl move) same bad)
    · exact none (changedTrialOfFailure q G g iy nw lt ls un (.inr move)
        (fun j jn ne => (same j jn ne).symm) bad)

end IU13B2.Dyadic.InternalTree.Loom
