import Quant843
import J821Paste
open IU823FO IU16410 Classical
noncomputable section
namespace IU843FO
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3800
open IU821FO (Typed Total Rel Borel Reads Small AllOpen OpenAt read_rel bit_one)

theorem real_mem (r : Real M) : M.mem r.v (C M) := (M.power_spec _ _).mpr r.sub

theorem Borel_read {T : M.obj} {B : Real M} (hb : Borel T B) {r b : Real M}
    (hr : Rel T r b) : read M T r.v = b.v := by
  apply pick_spec (p:=M.atPair T r.v) hr
  intro z hz
  obtain ⟨x,y,op,_⟩ := (hb.1 _).mp hz
  obtain ⟨ex,rfl⟩ := op_inj (M:=M) op
  exact hb.2.2 r y b hz hr

def MarkRead (B r : Real M) (i j : N M) :=
  ∃ l, ∀ k, OpenAt B (cp (cp i j) (cp l k)) r

/-- A true separator bit is exactly the union/intersection/open predicate
given by the returned code. A tail is the failure of every such bit through k. -/
theorem reads_digit {T : M.obj} {B r b : Real M} (hb : Borel T B)
    (h : Rel T r b) (good : Good M b.v) (i j : N M) :
    (digit M T r.v i = j ↔ MarkRead B r i j) ∧
    (j < digit M T r.v i ↔ ∀ k : N M, k ≤ j → ¬ MarkRead B r i k) := by
  have e (k : N M) : M.mem (cp i k).v b.v ↔ MarkRead B r i k :=
    bit_one.symm.trans (((read_rel hb.1).mp h) (cp i k))
  unfold digit
  rw [Borel_read hb h,first_mark good i j]
  exact ⟨eq_comm.trans ((good.2 _ _).symm.trans (e _)),
    forall_congr' fun k => imp_congr_right fun _ => not_congr (e k)⟩

theorem typed_total {R q A g s : M.obj}
    (d : IsRelation M R (C M) (C M) (Answer M q A g s))
    (e : ∀ r, M.mem r (C M) → ∃ b, M.atPair R r b) :
    Typed M R ∧ Total M R := by
  constructor
  · intro z hz
    obtain ⟨x,y,hx,hy,eq,_⟩ := (d z).mp hz
    exact ⟨⟨x,(M.power_spec _ _).mp hx⟩,⟨y,(M.power_spec _ _).mp hy⟩,eq⟩
  · intro a
    obtain ⟨b,hb⟩ := e a.v (real_mem a)
    exact ⟨⟨b,(M.power_spec _ _).mp (d.edge.mp hb).2.1⟩,hb⟩

theorem select_fibres (ad : AD M) {Y q s : M.obj} (hq : Maps M (C M) Y q)
    (hc : CountableOnto M Y q) (hs : Maps M (C M) (C M) s) (A g : M.obj) :
    ∃ T : M.obj, ∃ B E : Real M, Borel T B ∧ Small E ∧
      ∀ r : Real M, ¬ AllOpen E r →
      AtClass M q A g (read M q (read M s r.v)) (digit M T r.v) ∧
      ∀ i j : N M, (digit M T r.v i = j ↔ MarkRead B r i j) ∧
        (j < digit M T r.v i ↔ ∀ k : N M, k ≤ j → ¬ MarkRead B r i k) := by
  obtain ⟨R,hr,total⟩ := total_bound_relation hq hc hs A g
  obtain ⟨ty,toR⟩ := typed_total hr total
  obtain ⟨T,B,E,hb,small,ok⟩ :=
    IU821FO.printed_local_selection_measure_821 M ad R ty toR
  refine ⟨T,B,E,hb,small,?_⟩
  intro r he
  obtain ⟨b,rb⟩ := hb.2.1 r
  obtain ⟨good,ans⟩ := (hr.edge.mp (ok r b he rb)).2.2
  exact ⟨by unfold digit; rw [Borel_read hb rb]; exact ans,reads_digit hb rb good⟩

theorem class_envelope (ad : AD M) {Y q s m : M.obj} (hq : Maps M (C M) Y q)
    (hc : CountableOnto M Y q) (hs : Maps M (C M) (C M) s)
    (lm : IU842.law M.empty M.omega (IU842.allY (C M)) m) (A g : M.obj) :
    ∃ h : Fn M, Inside h ∧ ∃ E : Real M, Small E ∧ ∃ a, IU842.sub a (C M) ∧
      IU842.G m a M.empty ∧ ∀ r : Real M, ¬ AllOpen E r → ¬ M.mem r.v a →
      AtClass M q A g (read M q (read M s r.v)) h := by
  obtain ⟨T,_,E,_,small,ok⟩ := select_fibres ad hq hc hs A g
  obtain ⟨ih,a,ax,ga,he⟩ := digit_envelope lm T
  exact ⟨_,ih,E,small,a,ax,ga,fun r hr ha t ht tq =>
    ((ok r hr).1 t ht tq).trans (he _ (real_mem r) ha)⟩
end IU843FO
