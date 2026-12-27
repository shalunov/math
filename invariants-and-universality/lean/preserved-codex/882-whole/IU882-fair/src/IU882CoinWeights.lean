import IU882CoinCompact
import IU862FairUnique
open IU823FO IU16410 IU882 IU821FO Classical
noncomputable section
namespace IU882.Coin
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 5500000
set_option maxRecDepth 7000
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M} {r t : Γ → Real M}
variable {P T : Real M → Prop} {B x y z : Real M} {j k m n w : N M}
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
local infixl:70 " *ₘ " => times
variable {μ : M.obj}

def weight (a n : N M) := collect M fun x => M.mem x (PositiveQ M) ∧
  (qRead M x).num *ₘ pow n < a *ₘ (qRead M x).den

theorem weight_spec (a n : N M) (x : M.obj) : M.mem x (weight a n) ↔
    M.mem x (PositiveQ M) ∧ (qRead M x).num *ₘ pow n < a *ₘ (qRead M x).den := by
  apply collect_spec
  let i := V.root M
  exact sep _ ((numTimes (numQReadNum i) (Num.const _)).lt (numTimes (Num.const _) (numQReadDen i)))

theorem weightD (n : N M) (e : Num A a) : V A (fun t => weight (a t) n) := by
  apply V.spec (r:=fun t L => ∀ x, M.mem x L ↔ M.mem x (PositiveQ M) ∧
    (qRead M x).num *ₘ pow n < a t *ₘ (qRead M x).den)
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem (V.const _)).and
      ((numTimes (numQReadNum x) (Num.const _)).lt (numTimes e.up.up (numQReadDen x))))
  · exact fun t L => ⟨fun h => M.ext _ _ fun x => (h x).trans (weight_spec _ _ x).symm,
      by rintro rfl; exact weight_spec _ _⟩

theorem weight_zero (n : N M) : weight 0 n = M.empty := by
  apply M.ext; intro x
  rw [weight_spec,zero_mul]
  exact iff_of_false (fun h => lt0 _ h.2) (M.empty_spec _)

theorem weight_pos {a : N M} (h : 0 < a) (n : N M) :
    weight a n = RationalCut M ⟨a,pow n,h,pow_pos _⟩ :=
  M.ext _ _ fun x => (weight_spec _ _ _).trans (rationalCut_spec ⟨a,pow n,h,pow_pos _⟩ x).symm

theorem weight_mem (a n : N M) : M.mem (weight a n) (NumberCuts M) := by
  rcases zle a with rfl|h
  · rw [weight_zero]; exact numerical_zero _
  rw [weight_pos h]
  exact rationalCut_mem _

theorem weight_succ (a n : N M) :
    weight (S a) n = CutAdd M (weight a n) (weight 1 n) := by
  rcases zle a with rfl|h
  · rw [weight_zero,cutAdd_comm (numerical_zero M) (weight_mem _ _),
      cut_add_zero (weight_mem _ _)]
    rfl
  rw [weight_pos (llt (zle a) (next a)),weight_pos h,weight_pos (a:=1) (next 0),cut_add_rational]
  apply rationalCut_congr
  change S a *ₘ (pow n *ₘ pow n) = (plus (a *ₘ pow n) (1 *ₘ pow n)) *ₘ pow n
  rw [← add_mul,show S a = plus a 1 from by rw [show (1:N M) = S 0 from rfl,ps,p0],mul_assoc]

theorem stretch_times (a n : N M) : a *ₘ pow n = stretch a n := by
  apply D.ind (r:=fun n => a *ₘ pow n = stretch a n) _ _ _ n
  · let i := Num.norm (V.root M)
    exact (numTimes (Num.const _) (stretchD (Num.const _) i)).eq (stretchD (Num.const _) i)
  · rw [pow,stretch_zero,stretch_zero,mul_one]
  · intro i h; unfold pow at *
    rw [stretch_s,mul_add,h,stretch_s]

theorem weight_le (a n k : N M) :
    M.sub (weight a n) (weight 1 k) ↔ stretch a k ≤ pow n := by
  rcases zle a with rfl|h
  · rw [weight_zero,zero_stretch]
    exact ⟨fun _ => zle _,fun _ _ b => (M.empty_spec _ b).elim⟩
  let p : QPos M := ⟨a,pow n,h,pow_pos _⟩
  let q : QPos M := ⟨1,pow k,next 0,pow_pos _⟩
  rw [weight_pos h,weight_pos (a:=1) (next 0),← stretch_times]
  conv => rhs; rw [← one_mul (pow n)]
  constructor
  · intro e
    exact (total _ _).resolve_right fun b => qLt_irrefl q
      ((rationalCut_has q q).mp (e _ ((rationalCut_has p q).mpr b)))
  · rintro (b|b) x t
    · rw [← rationalCut_congr (a:=p) (b:=q) b]; exact t
    exact (rationalCut_spec q x).mpr ⟨((rationalCut_spec p x).mp t).1,
      qLt_trans ((rationalCut_spec p x).mp t).2 b⟩

open IU822Internal IU822Internal.DiagProb in
theorem pow_code (n : N M) : twoPower n.v (pow n).v := by
  obtain ⟨f,g,w⟩ := finite_values (S n) pow (stretchD (Num.const _) (Num.norm (V.root M)))
  refine ⟨nat_iff.mpr n.ok,nat_iff.mpr (pow n).ok,_,f,M.omega,M.empty,(1:N M).v,
    succ_iff.mpr rfl,g,zero_iff.mpr rfl,succ_iff.mpr rfl,?_,w n (next _),?_⟩
  · have i := w 0 (ltS.mpr (zle n)); rwa [pow,stretch_zero] at i
  intro x hx
  let i : N M := ⟨x,nat_sub_omega n x hx⟩
  exact ⟨(S i).v,_,_,succ_iff.mpr rfl,w i (ltS.mpr (.inr hx)),w (S i) (ltS.mpr (Sle.mpr hx)),
    (add_iff _ _).mpr (congrArg N.v (stretch_s 1 i))⟩

theorem fair_weight (l : NativeFair M μ) (n : N M) (x : Real M) :
    read M μ (TapeCylinder M n x) = weight 1 n := by
  obtain ⟨k,t,c⟩ := native_fair_cylinder l n x
  obtain rfl := twoPower_unique_native t (pow_code n)
  have m := l.1.1.2 _ (native_borel_cylinder n x)
  apply numerical_cut_ext m (weight_mem _ _)
  intro q
  rw [← marked_pos m,← cut_app,c.2.2 _ _ (cut_fraction _ _ q.den_pos),
    cut_ratio,cutHas,weight_spec,qRead_code,and_iff_right (qCode_mem _)]
end IU882.Coin
