import RR.ModelSigma
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

namespace Lottery

variable {F : N M → Real M → Real M} {Z : Real M → Prop}
variable {U V : N M → Real M} {t w : N M}

theorem sigma_single (u : Inside a) (v : Inside b) (d : N M)
    (q : ∀ j, j ≠ i → a j ≤ b j) (r : a i ≤ plus (b i) d) (n : N M) :
    sigma n a ≤ plus (sigma n b) d := by
  apply D.ind (r:=fun m => sigma m a ≤ plus (sigma m b) d) _ _ _ n
  · let j := Num.norm (V.root M)
    exact (sigmaD j (FnV.fixed u)).le ((sigmaD j (FnV.fixed v)).add (Num.const _))
  · rw [sigma0 u,sigma0 v]
    exact zle _
  intro j h
  rw [sigmaS u,sigmaS v]
  by_cases l : j = i
  · subst j
    rw [add_assoc]
    exact sum_mono (sigma_mono u v (fun k e => q k (ne_of_lt e))) r
  rw [add_assoc,comm (b j),←add_assoc]
  exact sum_mono h (q j l)

def mass (w : N M) (U : N M → Real M) (Z : Real M → Prop) :=
  tally (fun k => Z (U k)) w

def Diff (w d : N M) (U V : N M → Real M) :=
  ∀ Z, Region M Z → Inc Z → mass w U Z ≤ plus (mass w V Z) d

def trials (F : N M → Real M → Real M) (n t m w : N M) (U : N M → Real M)
    (Z : Real M → Prop) :=
  sigma m (fun j => mass w U (Event F n t Z j))

theorem trials_in (d : FamilyD M F) (p : Region M Z) (u : RowsD U)
    (n t w : N M) : Inside (fun j => mass w U (Event F n t Z j)) := by
  apply graph_exists
  apply tallyD (P:=fun z i => Event F n t Z (asN M z) (U i)) _ (Num.const _)
  exact eventD d p _ _ (Num.norm (V.root M)).up (u (Num.norm (V.last _)))

/-- One-sided discrepancy, in units of one of the w draws. The sum
is over m thresholds with no factor m in front of the error. -/
theorem shared_law (d : FamilyD M F) (f : Increasing F) (s : Switch F i n)
    (p : Region M Z) (z : Inc Z) (u : RowsD U) (v : RowsD V) (q : Diff w k U V)
    (m t : N M) :
    trials F n t m w U Z ≤ plus (trials F n t m w V Z) k := by
  obtain ⟨j,h⟩ := only_one d z s t
  apply sigma_single (i:=j) (trials_in d p u n t w) (trials_in d p v n t w) k
  · intro l e
    exact tally_mono (fun i => eventD d p n t (Num.const l) (u i))
      (fun i => eventD d p n t (Num.const l) (v i)) (fun _ _ => h l e _ _)
  exact q _ (fun x => eventD d p n t (Num.const _) x) (event_inc d f z _ _ _)

end Lottery

end Listing
end RR.Internal
