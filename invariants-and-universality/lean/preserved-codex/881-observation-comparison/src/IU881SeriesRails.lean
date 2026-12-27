import IU881EnergyTelescope
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding

variable {J : N M → Real M → M.obj}

def pathSum (J : N M → Real M → M.obj) (k : N M) (z : Real M) :=
  SumTo M (riseRow J z) k

theorem pathSumV (c : RailBank M J) : RailBank M (pathSum J) := by
  intro Γ A i y u v
  exact vSumTo (vgraph (V.const _) (c (Num.norm (V.last A)) v.up)) u

theorem path_row (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (z : Real M) :
    wordTable M (NumberCuts M) (fun k => J k z) :=
  word_table (c (Num.norm (V.root M)) (RV.const z)) (fun k => (p k).r.cut z)

theorem path_sum_step (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (k : N M) :
    pathSum J (S k) = fun z => CutAdd M (pathSum J k z) (J k z) := by
  funext z
  have r := path_row c p z
  exact (accSum r.1 r.2).step k

theorem path_sum_rails (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (n : N M) :
    CutRails M (pathSum J n) := by
  have h (k) : allRailCodes M (pathSum J k) → CutRails M (pathSum J k) :=
    rails_from_codes (fun v => pathSumV c (Num.const _) v) (fun z => sumTo_mem (path_row c p z).1 k)
  apply h
  apply D.ind (r:=fun k => allRailCodes M (pathSum J k)) _ _ _ n
  · apply D.allN
    have i := Num.norm (V.last (base M))
    exact (vcut (V.const (IU882.C M)) ((qReadV i.v).up.mem
      (pathSumV c (Num.norm (V.root M)).up.up (RV.view (V.last _))))).mem (V.const _)
  · rw [show pathSum J 0 = fun _ => M.empty from funext fun z => sumTo_zero (path_row c p z).1]
    exact rail_codes (fixedRails (numerical_zero _))
  intro k ih
  rw [path_sum_step c p]
  exact rail_codes ((h k ih).add (p k).r)

theorem path_sum_inc (c : RailBank M J) (p : ∀ k, UnitRail M (J k)) (z : Real M)
    {i j : N M} (l : i ≤ j) : M.sub (pathSum J i z) (pathSum J j z) := by
  revert l
  apply D.ind (r:=fun k => i ≤ k → M.sub (pathSum J i z) (pathSum J k z)) _ _ _ j
  · have k := Num.norm (V.root M)
    exact ((Num.const i).le k).imp (dsub (V.const _) (pathSumV c k (RV.const _)))
  · rintro (rfl|v)
    · exact subId _
    exact (lt0 i v).elim
  intro k ih u
  rcases u with rfl|v
  · exact subId _
  rw [path_sum_step c p]
  exact subChain (ih (ltS.mp v)) (cut_add_increasing ((path_sum_rails c p k).cut z) ((p k).r.cut z))

def capOne (M : Model.{u}) (X : M.obj) :=
  if M.sub (CutOne M) X then CutOne M else X

theorem capV (v : V A f) : V A (fun t => capOne M (f t)) :=
  V.ite (dsub (V.const _) v) (V.const _) v

theorem cap_unit (p : CutRails M P) : UnitRail M (fun z => capOne M (P z)) := by
  refine ⟨CutRails.branch ((fixedRails (cutOne_mem M)).sub p) (fixedRails (cutOne_mem _)) p,fun z => ?_⟩
  unfold capOne
  split
  · exact subId _
  rename_i h
  exact (cut_comparable (cutOne_mem M) (p.cut z)).resolve_left h

theorem cap_le (X : M.obj) : M.sub (capOne M X) X := by
  unfold capOne
  split
  · assumption
  exact subId _

theorem le_cap (u : M.sub X (CutOne M)) (v : M.sub X Y) : M.sub X (capOne M Y) := by
  unfold capOne
  split
  · exact u
  exact v

theorem rail_ordered_add_bound (p : UnitRail M P) (q : UnitRail M Q) (w : UnitRail M W)
    (l : FiniteCutLaw M μ) (e : M.mem E (ActualBorel M))
    (h : ∀ z, M.sub (P z) (W z) ∧ M.sub (W z) (CutAdd M (Q z) (P z))) :
    M.sub (railIntegral W μ E) (CutAdd M (railIntegral Q μ E) (railIntegral P μ E)) := by
  have a := p.separation w
  have r (z) : CutAdd M (separationCut M (P z) (W z)) (P z) = W z := by
    rw [separationCut,ite_eq_left (h z).1,slack_exact (p.r.cut z) (w.r.cut z) (h z).1 (w.b z)]
  have b := rail_order a q l e (fun z _ => bounded_cut_cancel _ _ _ (a.r.cut z) (q.r.cut z)
    (p.r.cut z) (a.b z) (q.b z) (p.b z) (by rw [r]; exact (h z).2))
  rw [rail_add a p w l e (fun z => (r z).symm)]
  have f := rail_cut p.r l e
  exact cut_add_mono (rail_cut a.r l e) f (rail_cut q.r l e) f b (subId _)

end IU881.Freeze
