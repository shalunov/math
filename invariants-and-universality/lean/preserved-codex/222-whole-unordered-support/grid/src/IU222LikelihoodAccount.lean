import IU222GrossPath
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Stopping
set_option maxHeartbeats 6500000
variable {P Q U : Real M → Prop} {X Y : Real M → Real M} {J F H : Real M → N M}
    {T : N M → Real M → Prop} {B R : N M → Real M → N M}
    {a b c d i j k m n o l q z : N M} {r s : Real M}


open Directions
variable {G : M.obj} {x C E u v : Real M} {f g : Fn M}
    {J₀ L T₀ U₀ V₀ : N M → Real M → N M} {W : Stream M} {h : N M}

open IU863.Labels.Walsh Lean.Grind.OrderedRing
open Switch (nweight)
set_option maxHeartbeats 9000000
variable {W₀ : N M → N M → Real M → N M}

open Likelihood

open Switch (prodN prod0 prodS prodD)
variable {t u₀ : N M}

theorem exp_join (a i j : N M) : weighted (expN a i) (expN a j) = expN a (plus i j) := by
  refine D.ind (r:=fun j => weighted (expN a i) (expN a j) = expN a (plus i j)) ?_ ?_ ?_ j
  · let j := Num.norm (V.root M)
    exact (weightedD (Num.const _) (expD (Num.const _) j)).eq (expD (Num.const _)
      ((Num.const _).add j))
  · rw [exp0,wt_one,p0]
  intro k h; rw [expS,← wt_assoc,h,ps,expS]

theorem rest_step (u : i < m) :
    IU823FO.cut m i = S (IU823FO.cut m (S i)) := by
  obtain ⟨k,rfl⟩ := IU821FO.apart (Sle.mpr u)
  rw [cut_plus,sp,← ps,cut_plus]

def account (P : Real M → Prop) (X Y : Real M → Real M) (d t z m : N M) (r : Real M)
    (i : N M) :=
  weighted (prodN (ticket P X Y d t z r) i) (expN (cubeScale z) (IU823FO.cut m i))

theorem account_in (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (d t z m : N M) (r : Real M) :
    Inside (account P X Y d t z m r) := by
  let i := Num.norm (V.root M)
  exact graph_exists (weightedD (prodD (FnV.fixed (ticket_in p x y d t z r)) i)
    (expD (Num.const _) ((Num.const _).cut i)))

theorem account_costs (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (l : 0 < z) (b : favorable P X Y d t r) (m : N M) :
    Costs P X Y (X r) (Y r) d t m (account P X Y d t z m r) := by
  intro i h e
  have v : 0 < account P X Y d t z m r i :=
    wt_positive (gross_pos p x y l b i) (exp_pos (wt_positive l (wt_positive l l)) _)
  refine ⟨v,fun u => actual_upper p x y 0 d z i r (above_down u l ?_)⟩
  rw [account,account,rest_step e,expS,prodS (ticket_in p x y d t z r),ticket,ite_eq_right (nlt h)]
  apply nle.mp
  simp only [gross,nweight,nCube,Decode.square]; grind

theorem gross_growth (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (v : 0 < d) (b : favorable P X Y d t r)
    (e : Overshoot P X Y (X r) (Y r)) (a : N M) :
    ∃ m, t < m ∧ ∀ z, 0 < z →
      weighted (pow a) (expN (cubeScale z) m) < prodN (ticket P X Y d t z r) m := by
  obtain ⟨m,h,w⟩ := e d v t a
  refine ⟨m,h,fun z l => ?_⟩
  have u := w _ (account_in p x y d t z m r) (account_costs p x y l b m)
  rw [account,gross_start p x y,exp_join,rest (.inr h),account,(cut_le _ _).mpr (refl m),
    exp0,wt_one] at u
  exact u

end Stopping
end IU222FO.Decode
