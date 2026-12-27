import YuTreeGain

/-! On a gap of at least 2^(-b), each group of 2^b further failures
costs at least half the remaining mass. All iterations use internal
induction and the test sizes are computed by shifts. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

namespace Exit
variable {U : Real M} {b : N M}

def Drop (b j p q : N M) := plus (stretch q b) (stretch q j) ≤ stretch p b

theorem combineDrop {j p q r : N M} (u : Drop b j p q) (v : Drop b j q r) :
    Drop b (S j) p r := by
  have s : r ≤ q := cancel_stretch (ll (leP _ _) v)
  rw [Drop,stretch_s,← add_assoc]
  exact ll (sum_mono v (stretch_mono j s)) u

theorem group_drop (h : Uniform U b) (n j : N M) :
    ∀ k, Drop b j (cost U n k) (cost U n (plus k (pow j))) := by
  apply D.ind (r:=fun i => ∀ k, Drop b i (cost U n k) (cost U n (plus k (pow i)))) _ _ _ j
  · apply D.allN
    let i := (Num.norm (V.root M)).up
    let k := Num.norm (V.last (base M))
    let t := costD U n (k.add (stretchD (Num.const 1) i))
    exact ((stretchD t (Num.const b)).add (stretchD t i)).le
      (stretchD (costD U n k) (Num.const b))
  · intro k
    rw [Drop,pow,stretch_zero,show (1 : N M) = S 0 from rfl,ps,p0,stretch_zero]
    have g := contraction h n k
    have e : cost U n (S k) ≤ cost U n k := cancel_stretch (ll (leP _ _) g)
    exact ll (monoR _ e) g
  intro i ih k
  rw [pow,stretch_s,← add_assoc]
  exact combineDrop (ih k) (ih (plus k (pow i)))

theorem halves (h : Uniform U b) (n k : N M) :
    plus (cost U n (plus k (pow b))) (cost U n (plus k (pow b))) ≤ cost U n k := by
  apply cancel_stretch (n:=b)
  rw [stretch_add]
  exact group_drop h n b k

theorem block_budget (h : Uniform U b) (n i : N M) :
    stretch (cost U n (stretch i b)) i ≤ pow n := by
  apply D.ind (r:=fun j => stretch (cost U n (stretch j b)) j ≤ pow n) _ _ _ i
  · let j := Num.norm (V.root M)
    exact (stretchD (costD U n (stretchD j (Num.const b))) j).le (Num.const _)
  · rw [stretch_zero]
    exact size_le (hitsR _ _ _) _
  intro j ih
  rw [show S j = plus j 1 by rw [show (1 : N M) = S 0 from rfl,ps,p0],
    stretch_add,show plus j 1 = S j by rw [show (1 : N M) = S 0 from rfl,ps,p0],
    stretch_s,← stretch_add]
  exact ll (stretch_mono j (halves h n (stretch j b))) ih

end Exit
end IU8114
