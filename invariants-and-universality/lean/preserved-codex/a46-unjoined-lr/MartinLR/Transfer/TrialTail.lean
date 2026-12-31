import MartinLR.Transfer.Run

/-! Counting all interval trials, including all initial ranks.
The last lemma passes the prefix counts to the actual event without
an independence assumption on those counts. -/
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


open MartinLR.Grid RR.Internal.Cubical BitOrder
namespace CDF
variable {c x z u v n m j : N M} {f : Fn M} {a b y t r : Real M}

namespace Kernel
variable {k l T r s i h : N M} {H : N M → Fn M} {g : Fn M}
  {I J K L : Γ → N M}

namespace Mesh
variable {b m w a : N M} {F : Γ → Fn M} {W X : Γ → N M}

namespace Trial
variable {d θ j a₀ a₁ a₂ : N M} {R O Y Z B : Real M}

open Rates
variable {s : N M} {V : N M → N M → N M → N M → Prop}
def Data (V : N M → N M → N M → N M → Prop) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {I J K L : Γ → N M}, Num A I → Num A J →
    Num A K → Num A L → D A (fun z => V (I z) (J z) (K z) (L z))

def Miss (V : N M → N M → N M → N M → Prop) (s y : N M) :=
  ∃ i, i<samples s ∧ ∃ r, r<ranks s ∧
    tally (fun j => V i r j y) (countTrials s) < Prediction.quota s

theorem bound_trials (q : 10≤s) (v : Data V)
    (exp : ∀ i, i<samples s → ∀ r, r<ranks s → Experiment (V i r) s l) :
    pow (6*s)*tally (Miss V s) l≤l := by
  have a := Rates.count_failures (n:=l) (C:=fun i r => score (V i r)) q
    (fun i r j y => tallyD (P:=fun _ k => V _ _ k _)
      (v i.up r.up (Num.norm (IU823FO.V.last _)) y.up) j)
    (fun i h r g => by
      have b := valid_run (fun j y => v (Num.const _) (Num.const _) j y)
        q (exp i h r g)
      simpa only [←Counting.mul_eq,Limit.mul_bridge] using b)
  simp only [←Counting.mul_eq,Limit.mul_bridge] at a
  exact a

variable {T : N M → N M → Prop} {P : N M → Prop}
theorem settled (t : SeqDef M T)
    (dec : ∀ j, j<n → ∀ k m, k≤m → T m j → T k j)
    (exactP : ∀ j, j<n → (P j ↔ ∀ k, T k j)) :
    ∃ k, ∀ j, j<n → (T k j ↔ P j) := by
  let H := fun i => ∃ k, ∀ j, j<i → T k j → ∀ m, T m j
  have u : LocalPred M H := by
    intro Γ A I i
    let k := Num.norm (IU823FO.V.last A)
    let j := Num.norm (IU823FO.V.last A.up)
    let m := Num.norm (IU823FO.V.last A.up.up)
    exact D.exN (D.allN ((j.lt i.up.up).imp
      ((t k.up j).imp (D.allN (t m j.up)))))
  suffices a : H n by
    obtain ⟨k,r⟩ := a
    exact ⟨k,fun j l => ⟨fun b => (exactP j l).mpr (r j l b),
      fun b => (exactP j l).mp b k⟩⟩
  apply D.ind (r:=fun i => i≤n → H i) _ _ _ n (refl _)
  · let i := Num.norm (IU823FO.V.root M)
    exact (i.le (Num.const _)).imp (u i)
  · exact fun _ => ⟨0,fun i l => (lt0 _ l).elim⟩
  intro i ih l
  obtain ⟨k,a⟩ := ih (le_of_lt (Sle.mp l))
  have b : ∃ m, T m i → ∀ j, T j i := by
    by_cases x : ∀ j, T j i
    · exact ⟨0,fun _ => x⟩
    obtain ⟨m,y⟩ := Classical.not_forall.mp x
    exact ⟨m,fun z => (y z).elim⟩
  obtain ⟨m,b⟩ := b
  refine ⟨plus k m,fun j v z => ?_⟩
  rcases ltS.mp v with rfl|f
  · exact b (dec _ (Sle.mp l) _ _ (leQ _ _) z)
  exact a j f (dec _ (IU823FO.trans f (Sle.mp l)) _ _ (leP _ _) z)

theorem finite_count (t : SeqDef M T) (p : LocalPred M P)
    (dec : ∀ j, j<n → ∀ k m, k≤m → T m j → T k j)
    (exactP : ∀ j, j<n → (P j ↔ ∀ k, T k j))
    (many : ∀ k, m≤tally (T k) n) : m≤tally P n := by
  obtain ⟨k,a⟩ := settled t dec exactP
  exact ll (many k) (tally_mono (fun i => t (Num.const _) i) p (fun j l => (a j l).mp))

end Trial
end Mesh
end Kernel
end CDF
end MartinLR.Transfer
