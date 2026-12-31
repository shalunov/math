import Directed.PauseCodes
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def enough (f : Fn M) (n m : N M) := ∀ i, i ≤ n → f i ≤ m
def fence (f : Fn M) (n : N M) := minim (enough f n)

theorem fenceD (h : Inside f) (u : Num A p) : Num A (fun z => fence f (p z)) := by
  apply minD (P:=fun z => enough f (p z))
  apply D.allN
  let i := Num.norm (V.last A.up)
  exact (i.le u.up.up).imp (((FnV.fixed h).call i).le (Num.norm (V.last A)).up)

theorem guarded (h : Inside f) (v : i ≤ n) : f i ≤ fence f n := by
  obtain ⟨w,b⟩ := finite_bound h (S n)
  have u : LocalPred M (enough f n) := by
    intro Γ A _ q
    apply D.allN
    let j := Num.norm (V.last A)
    exact (j.le (Num.const n)).imp (((FnV.fixed h).call j).le q.up)
  exact (min_spec u ⟨w,fun j a => b j (ltS.mpr a)⟩).1 i v

def demandCap (f : Fn M) (i w : N M) := plus i (fence f (cp i w))

def guessStep (f : Fn M) (i w : N M) :=
  let c := demandCap f i w
  cp w (cp c (cp c (pow (S i))))

def guess (f : Fn M) := iter 0 (guessStep f)
def proposed (f : Fn M) (i : N M) := demandCap f i (guess f i)
def told (b : Fn M) (X : Real M) (i : N M) := cp (b i) (rank X (S i))

theorem capD (h : Inside f) (u : Num A p) (v : Num A q) :
    Num A (fun z => demandCap f (p z) (q z)) := u.add (fenceD h (u.cp v))

theorem guessSteps (h : Inside f) : Step (guessStep f) :=
  fun i w => let c := capD h i w
             w.cp (c.cp (c.cp (stretchD (Num.const 1) i.s)))

theorem guess_in (h : Inside f) : Inside (guess f) :=
  graph_exists (Num.iter (s:=fun _ => guessStep f) (Num.const 0) (Num.norm (V.root M))
    (guessSteps h (Num.norm (V.last _)).up (Num.norm (V.last _))))

theorem proposed_in (h : Inside f) : Inside (proposed f) :=
  graph_exists (capD h (Num.norm (V.root M))
    ((FnV.fixed (guess_in h)).call (Num.norm (V.root M))))

theorem told_in (h : Inside b) (X : Real M) : Inside (told b X) :=
  graph_exists (((FnV.fixed h).call (Num.norm (V.root M))).cp
    (rankD (RV.const X) (Num.norm (V.root M)).s))

theorem demand_le (h : Inside f) (v : w ≤ guess f i) :
    moveI f i w ≤ proposed f i :=
  ll (guarded (i:=cp i w) h (cpMono (refl _) v)) (leQ _ _)

theorem reported (h : Inside f) (X : Real M) (j : N M) :
    runI f (told (proposed f) X) j ≤ proposed f j := by
  let t := told_in (proposed_in h) X
  apply demand_le (w:=stateI f (told (proposed f) X) j) h
  apply D.ind (r:=fun i => stateI f (told (proposed f) X) i ≤ guess f i) _ _ _ j
  · let u := Num.norm (V.root M)
    exact (codeI h (FnV.fixed t) u).le ((FnV.fixed (guess_in h)).call u)
  · rw [stateI,guess,iter_zero 0 (stI h t),iter_zero 0 (guessSteps h)]
    exact refl _
  intro i z
  rw [stateI,guess,iter_succ 0 (stI h t),iter_succ 0 (guessSteps h)]
  exact cpMono z (cpMono (demand_le h z) (cpMono (refl _) (le_of_lt (rank_bound _ _))))

end Game

end Observation

end Directed
