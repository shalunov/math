import MartinLR.RankStops

/-! Numerical ordering programs can return arbitrary data outside the level.
Discard those entries, so the actual output alphabet is internally finite. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR
open Classical Computes RR.Internal.Chart RR.Internal.Consumer
open FirstJump.Internal.Shifted (Regular present presentVarD Decided decidedD regular_decides
  Refines stable_decisions join_window)
universe u
variable {M : Model.{u}} {b B m r s t v x y : Real M} {d e g i j n q w : N M}
variable {Γ : Type u} {C : Ctx M Γ} {X Y Z U : Γ → Real M} {I J K : Γ → N M}
set_option maxHeartbeats 2300000
set_option maxRecDepth 5000

def rankAt (n g w : N M) := if Level n w then look g w else 0

theorem rankAtD (a : Num C I) (h : Num C J) (u : Num C K) :
    Num C (fun z => rankAt (I z) (J z) (K z)) :=
  Num.cond (IU821FO.levelD a u) (h.look u) (Num.const 0)

theorem rankAtIn (n g : N M) : Inside (rankAt n g) :=
  graph_exists (rankAtD (Num.const n) (Num.const g) (Num.norm (V.root M)))

def normalizeOrder (n g : N M) := IU823FO.tab (S (lastWord n)) (rankAt n g)
def orderLimit (n : N M) := S (IU823FO.tab (S (lastWord n)) (fun _ => pow n))
def Letter (n g : N M) := Weighted.Ordering n g ∧ normalizeOrder n g = g

theorem widthD (a : Num C I) : Num C (fun z => S (lastWord (I z))) :=
  ((FnV.fixed (lastWordPC (o:=look (0 : N M)) ident).1).call a).s

theorem normalizeOrderD (a : Num C I) (h : Num C J) :
    Num C (fun z => normalizeOrder (I z) (J z)) :=
  Num.tab (r:=fun z => rankAt (I z) (J z)) (widthD a)
    (rankAtD a.up h.up (Num.norm (V.last C)))

theorem letterD (a : Num C I) (h : Num C J) : D C (fun z => Letter (I z) (J z)) :=
  (Weighted.orderingD a h).and ((normalizeOrderD a h).eq h)

theorem orderLimitD (a : Num C I) : Num C (fun z => orderLimit (I z)) := by
  apply Num.s
  apply Num.tab (r:=fun z _ => pow (I z)) (widthD a)
  exact stretchD (Num.const 1) a.up

theorem normalize_look (g : N M) (l : Level n w) :
    look (normalizeOrder n g) w = look g w := by
  unfold normalizeOrder
  rw [look_tab (rankAtIn n g) (ltS.mpr (level_le _ _ l))]
  exact ite_eq_left l

theorem normalize_eq_iff {h : N M} :
    normalizeOrder n g = normalizeOrder n h ↔
      ∀ w, Level n w → look g w = look h w := by
  refine ⟨fun t w l => ?_,fun a => ?_⟩
  · rw [← normalize_look g l,t,normalize_look h l]
  apply Cubical.tab_eq (rankAtIn n g) (rankAtIn n h)
  intro w _
  by_cases l : Level n w
  · exact (ite_eq_left l).trans ((a w l).trans (ite_eq_left l).symm)
  exact (ite_eq_right l).trans (ite_eq_right l).symm

theorem normalize_letter (a : Weighted.Ordering n g) : Letter n (normalizeOrder n g) := by
  refine ⟨⟨fun w l => ?_, fun w v l t h => ?_⟩,normalize_eq_iff.mpr (fun _ l => normalize_look g l)⟩
  · rw [normalize_look g l]; exact a.1 w l
  exact a.2 w v l t ((normalize_look g l).symm.trans (h.trans (normalize_look g t)))

theorem Letter.bound (a : Letter n g) : g < orderLimit n := by
  rw [← a.2]
  apply ltS.mpr
  apply Cubical.tab_le (rankAtIn n g) (graph_exists (Num.const (pow n)))
  intro w _
  by_cases l : Level n w
  · unfold rankAt; rw [ite_eq_left l]; exact (a.1.1 w l).2
  unfold rankAt; rw [ite_eq_right l]; exact zle _

end MartinLR
