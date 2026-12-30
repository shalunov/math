import FirstJump.Majorants.ShiftedAdapter
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Majorants.Internal
open FirstJump.Majorants.Internal.L2
open FirstJump.ModelRecovery (Adjoins)
open FirstJump.RecoveryInternal (Cuts)
noncomputable section
namespace FirstJump.Majorants.EstimateTest
universe u
variable {M : Model.{u}} {lev row : Fn M} {E Y : Real M}
variable {l a : N M} {F : Real M → M.obj}
variable {G : Real M → Fn M} {b₀ : Real M → Real M}
variable {L P : Real M → Real M → Prop} {t y : Real M → Real M} {C : Cuts M}
variable (ad : AD M) (e : Inside lev) (cap : OpenTrim E lev)
variable (gdef : L2.Graph G) (cont : L2.Continuous G) (r : Inside row)
variable (idx : ∀ n, lev (row n) = S n)
variable (s : ∀ x, FirstJump.Majorants.Internal.Family E lev (b₀ x) (G x))

/- Elaborate the partially applied *actual* receiver. Its remaining arguments
are printed so a downstream client sees exactly what is still required. -/
#check FirstJump.EstimateReceiver.recover (F:=F) (L:=L) (P:=P) (t:=t) (y:=y)
  (a:=a) (G:=C) (Y:=Y) (l:=l) (D:=clipped E b₀ G row l)
  (ad:=ad) (grid:=(major_for_receiver ad e cap gdef cont r idx s).1)

#check FirstJump.EstimateReceiver.recover (F:=F) (L:=L) (P:=P) (t:=t) (y:=y)
  (a:=a) (G:=C) (Y:=Y) (l:=l) (D:=clipped E b₀ G row l)
  (ad:=ad) (grid:=grid_majorant_succ ad gdef cont r idx s)

#print FirstJump.ModelRecovery.target
#print FirstJump.EstimateReceiver.Lower
#print FirstJump.Majorants.Internal.L2.clipped
#check @FirstJump.Majorants.Internal.L2.target_grid
#check @FirstJump.Majorants.Internal.L2.target_seed_cap
end FirstJump.Majorants.EstimateTest

namespace FirstJump.Majorants.ShiftedTest
universe u
open FirstJump.Internal.Shifted (Selection tables chartRow ConditionP K Names)
variable {M : Model.{u}} {F : Real M → M.obj} {E : Real M} {d : N M}
variable {f β C τ μ : Real M → Real M} {B : Cuts M}
variable (ad : AD M) (h : Selection F E d f β C τ μ)

/- Keep the original selection and its original coding plan. -/
#check FirstJump.EstimateReceiver.recover (F:=F)
  (L:=fun x => K (β x) (Names (C x)))
  (P:=fun x r => ConditionP (β x) (C x) (μ x) (τ x) r d)
  (t:=μ) (y:=f) (choice:=h.params.condition)
  (a:=lo (lo d)) (G:=B) (Y:=sample (hi d)) (l:=lo (hi d))
  (D:=selected_event β C d) (ad:=ad) (grid:=h.grid)

#check @selected_match
#check @selected_fiber
#check @selected_on_prefix
#check @selected_target_grid
#check @selected_target_seed_cap
#check @selected_grid_budget
end FirstJump.Majorants.ShiftedTest
