import IU4101AllRankNOR

open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology
open IU4101RawCoordinates IU4101RawPayload IU4101NumericBorel IU4101ActualRankQueries
open IU4101TwoSortStage IU4101LimitSlotBorel IU4102.Native Classical
noncomputable section
namespace IU4101MarkerSpine
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 31000000
set_option maxRecDepth 12400
local instance instMem (M : Model.{u}) : Membership M.obj M.obj := membership M

/-- A successor marker has the unique preceding-rank owner. At a
nonzero limit every genuine earlier owner is available. The
actual ordinal ranking is the original RawPlan.I, not numeral order. -/
def MarkStep (P : RawPlan M) (s r : N M) :=
  IU4102.succ (rank P.I s) (rank P.I r) ∨
    IU4102.lim (rank P.I r) ∧ M.mem (rank P.I s) (rank P.I r)

theorem mark_step_code (P : RawPlan M) {s r : Γ → N M} (ds : Num A s) (dr : Num A r) :
    IU823FO.D A (fun x => MarkStep P (s x) (r x)) := by
  let ds' := rank_code (V.const P.I) ds
  let dr' := rank_code (V.const P.I) dr
  exact (succ_code ds' dr').or ((limit_code dr').and (ds'.mem dr'))

theorem step_below {P : RawPlan M} {s r : N M} (h : MarkStep P s r) :
    M.mem (rank P.I s) (rank P.I r) := by
  rcases h with x|⟨_,x⟩
  · exact (x (rank P.I s)).mpr (.inr rfl)
  · exact x

def origin (w : N M) := look w 0
def head (w : N M) := look w (pred (lo w))

structure Legal (P : RawPlan M) (r w : N M) : Prop where
  nonempty : 0 < lo w
  ends : head w = r
  ranks : ∀ k : N M, k < lo w → active P (look w k)
  next : ∀ k : N M, S k < lo w → MarkStep P (look w k) (look w (S k))

theorem legal_code (P : RawPlan M) {r w : Γ → N M} (dr : Num A r) (dw : Num A w) :
    IU823FO.D A (fun x => Legal P (r x) (w x)) := by
  have all : IU823FO.D A (fun x => ∀ k : N M, k < lo (w x) → active P (look (w x) k)) := by
    apply IU823FO.D.allN
    let k := Num.norm (V.last A)
    exact (k.lt dw.up.lo).imp (active_code P (dw.up.look k))
  have pairs : IU823FO.D A (fun x => ∀ k : N M, S k < lo (w x) →
      MarkStep P (look (w x) k) (look (w x) (S k))) := by
    apply IU823FO.D.allN
    let k := Num.norm (V.last A)
    exact (k.s.lt dw.up.lo).imp (mark_step_code P (dw.up.look k) (dw.up.look k.s))
  exact (((Num.const 0).lt dw.lo).and (((dw.look dw.lo.pred).eq dr).and (all.and pairs))).congr
    (fun x => ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.nonempty,h.ends,h.ranks,h.next⟩⟩)

theorem zero_le (a : N M) : (0 : N M) ≤ a :=
  (total 0 a).resolve_right (lt0 _)

theorem last_lt {w : N M} (h : 0 < lo w) : pred (lo w) < lo w := by
  rcases casesN (lo w) with nil|⟨n,e⟩
  · exact (lt0 _ (nil ▸ h)).elim
  · rw [e,pred_s]
    exact next n

theorem last_succ {w : N M} (h : 0 < lo w) : S (pred (lo w)) = lo w := by
  rcases casesN (lo w) with nil|⟨n,e⟩
  · exact (lt0 _ (nil ▸ h)).elim
  · rw [e,pred_s]

theorem owner_active {P : RawPlan M} {r w : N M} (h : Legal P r w) : active P r :=
  h.ends ▸ h.ranks _ (last_lt h.nonempty)

theorem origin_active {P : RawPlan M} {r w : N M} (h : Legal P r w) : active P (origin w) :=
  h.ranks _ h.nonempty

def single (r : N M) := tab 1 (fun _ => r)

theorem single_code {r : Γ → N M} (dr : Num A r) : Num A (fun x => single (r x)) :=
  (Num.const 1).tab dr.up

theorem single_len (r : N M) : lo (single r) = 1 := lo_tab _ _

theorem single_read (r : N M) : look (single r) 0 = r := by
  unfold single
  exact look_tab (graph_exists (Num.const r)) (next 0)

theorem single_legal {P : RawPlan M} {r : N M} (hr : active P r) :
    Legal P r (single r) := by
  refine ⟨by rw [single_len]; exact next 0,?_ ,?_ ,?_⟩
  · simp only [head,single_len,show (1 : N M) = S 0 from rfl,pred_s,single_read]
  · intro k h
    rw [single_len] at h
    rcases ltS.mp h with rfl|bad
    · rwa [single_read]
    · exact (lt0 _ bad).elim
  · intro k h
    rw [single_len] at h
    rcases ltS.mp h with z|bad
    · exact (sn _ z).elim
    · exact (lt0 _ bad).elim

theorem snoc_legal {P : RawPlan M} {s r w : N M} (h : Legal P s w)
    (ar : active P r) (sr : MarkStep P s r) : Legal P r (snoc w r) := by
  refine ⟨by rw [snoc_len]; exact IU823FO.trans h.nonempty (next _),?_,?_,?_⟩
  · simp only [head,snoc_len,pred_s,snoc_read_last]
  · intro j hj
    rw [snoc_len] at hj
    rcases ltS.mp hj with rfl|old
    · simpa only [snoc_read_last] using ar
    · rw [snoc_read_old _ _ old]
      exact h.ranks _ old
  · intro j hj
    rw [snoc_len] at hj
    rcases ltS.mp hj with end'|old
    · have jj : j < lo w := end' ▸ next j
      have k : j = pred (lo w) := by rw [←end',pred_s]
      rw [snoc_read_old _ _ jj,end',snoc_read_last,k]
      change MarkStep P (head w) r
      rwa [h.ends]
    · rw [snoc_read_old _ _ old,snoc_read_old _ _ (IU823FO.trans (next j) old)]
      exact h.next _ old

def trim (w : N M) := tab (pred (lo w)) (fun k => look w k)

theorem trim_code {w : Γ → N M} (dw : Num A w) : Num A (fun a => trim (w a)) :=
  dw.lo.pred.tab (dw.up.look (Num.norm (V.last A)))

theorem trim_len (w : N M) : lo (trim w) = pred (lo w) := lo_tab _ _

theorem trim_read {w j : N M} (h : j < pred (lo w)) : look (trim w) j = look w j :=
  look_tab (graph_exists ((Num.const w).look (Num.norm (V.root M)))) h

theorem trim_legal {P : RawPlan M} {r w : N M} (h : Legal P r w) (long : 0 < pred (lo w)) :
    Legal P (head (trim w)) (trim w) ∧ MarkStep P (head (trim w)) r := by
  have before : pred (lo w) < lo w := last_lt h.nonempty
  have length : 0 < lo (trim w) := by rwa [trim_len]
  refine ⟨⟨length,rfl,?_,?_⟩,?_⟩
  · intro k m
    rw [trim_len] at m
    rw [trim_read m]
    exact h.ranks _ (IU823FO.trans m before)
  · intro k m
    rw [trim_len] at m
    rw [trim_read m,trim_read (IU823FO.trans (next _) m)]
    exact h.next _ (IU823FO.trans m before)
  · have e : S (pred (lo (trim w))) = pred (lo w) := (last_succ length).trans (trim_len w)
    have t : pred (lo (trim w)) < pred (lo w) := by simpa only [trim_len] using last_lt length
    have h' := h.next (pred (lo (trim w))) (e.symm ▸ before)
    rw [e] at h'
    unfold head at *
    rw [trim_read t,←h.ends]
    exact h'

theorem origin_snoc (w r : N M) (hw : 0 < lo w) :
    origin (snoc w r) = origin w := snoc_read_old w r hw

theorem origin_trim (w : N M) (hw : 0 < pred (lo w)) :
    origin (trim w) = origin w := trim_read hw

end IU4101MarkerSpine
