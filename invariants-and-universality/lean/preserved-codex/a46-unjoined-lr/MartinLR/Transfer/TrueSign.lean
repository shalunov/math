import MartinLR.Transfer.NamedDraw
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {q l d z' : N M}

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite
variable {F : Real M} {name : N M}
variable (allowed : E U)
variable (written : Implements (join d₁ U) e₁ (report J (J.observer B v v' y')))
variable (actual : Joint.graph L C.K U R T) (rand : MartinLof Z R)

theorem lengths (a : N M) :
    prevLen (info (hi a))≤a ∧ nextLen (info (hi a))≤a := by
  have h (j) := Joint.right_le (M:=M) j
  have t : hi (hi (hi (hi (hi (hi (info (hi a)))))))≤a := by
    unfold info
    repeat first | exact h _ | apply ll (h _)
  exact ⟨ll (lo_le _) t,ll (h _) t⟩

theorem guess_prior (g : Agree D D' m) (u : a'≤m) :
    priorWord (hi a') D=priorWord (hi a') D' := by
  rw [priorWord,priorWord,cyl_eq (g.mono (ll (lengths _).1 u))]
theorem guess_target (g : Agree D D' m) (u : a'≤m) :
    targetWord (hi a') D=targetWord (hi a') D' := by
  rw [targetWord,targetWord,cyl_eq (g.mono (ll (lengths _).2 u))]

theorem outcome_eq (k c x t j l z s i r : N M) (T : Real M) :
    let a := branch J k c x t
    let q := lo x
    let u := pick J O k c q l z s i r T
    outcome C.K (data J O k c x t j l z s i r T) T =
      output J O a k c q l z s i u T := by
  intro a q u
  have b : decode (mask (ceiling J k) (slice J a k c q l z s i))=slice J a k c q l z s i :=
    decode_eq (sliceD J _ _ _ _ _ _ _ _) (fun _ w => used_bound J w.1)
  unfold a q at b
  simp only [outcome,projection,dimension,region,width,rule,data,record,hi_cp,lo_cp,b,
    rule_eq J O (branchIn J k c x t)]
  exact function_actual J O (branchIn J _ _ _ _) _ _ _ _ _ _ _ _ _

theorem sign_result (h : MonotoneLengths J O k) (g : Allocation.Safe J O D T k c x t j l z)
    (s : i<Schedule.lanes (plan c (lo x)).s)
    (a' : N M) (e : hi a'=data J O k c x t j l z (Allocation.phase J O T (lo x) j) i
      (sampleRank c (lo x) (rankStart J O (lo x) j) i T) T)
    (right : Agree D' D a') (r : MartinLof Z R)
    (w : Possible C.K R D' (hi a') d) (b : maps C.K (hi a') u R T) :
    0<Signs.prior d ∧ 0<Signs.target d ∧
      (Signs.sampled d=Signs.prior d → Signs.actual d u=Signs.target d) ∧
      (ActualWin J O D T k c x t j l z σ i → (signs σ i ↔ u=1) → Signs.count d (Signs.prior d) u) := by
  have rate : 2≤factor (hi a') := by
    rw [e]; simp only [factor,data,record,lo_cp,hi_cp];exact delta _ _
  obtain ⟨p,v,m,q,l₀⟩ := results rate r w b
  rw [guess_prior right (refl _)] at v
  rw [guess_target right (refl _)] at m
  rw [e,outcome_eq] at q
  rw [e] at p v m l₀
  simp only [priorWord,targetWord,prevLen,nextLen,sampled,info,data,record,details,hi_cp,lo_cp] at p v m
  refine ⟨v.symm ▸ ltS.mpr (zle _),m.symm ▸ ltS.mpr (zle _),?_,?_⟩
  · intro t'
    rw [q,←p,t',v,m]
    exact true_word J O h g s
  intro f e'
  apply l₀
  let s' := Allocation.phase J O T (lo x) j
  have b₀ : LocalPred M (slice J (branch J k c x t) k c (lo x) l z s' i) := sliceD J (branch J k c x t) k c (lo x) l z s' i
  have b₁ := decode_eq (m:=ceiling J k) b₀ (fun _ w => used_bound J w.1)
  unfold s' at b₁
  simp only [sampled,info,details,projection,dimension,region,width,rule,threshold,factor,
    data,record,lo_cp,hi_cp,b₁,rule_eq J O (branchIn J k c x t),v,←propext e']
  exact f

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer
