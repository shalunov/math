import RR.ModelFlowCost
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
namespace Shift

namespace Energy
variable {F H : Real M → N M} {c : Coins m} {Y : Γ → Real M} {r : Rays M}

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩
local instance : Std.Associative (@times M) := ⟨fun a b c => (Grid.chain a b c).symm⟩
local instance : Std.Commutative (@times M) := ⟨times_comm⟩
variable {U W₁ : Real M → N M}

variable {I J L : Γ → N M} {X : N M → Real M → N M}

def GoodList (w l : N M) := Lists (Level w) (pow w) (look l)
theorem powD (i : Num A I) : Num A (fun z => pow (I z)) := stretchD (Num.const 1) i

theorem listD (w : Num A I) (l : Num A L) : D A (fun z => GoodList (I z) (L z)) := by
  apply D.and
  · apply D.allN
    apply D.allN
    let i := (Num.norm (V.last A)).up
    let j := Num.norm (V.last A.up)
    let n := (powD w).up.up
    let u := l.up.up
    exact (i.lt n).imp ((j.lt n).imp (((u.look i).eq (u.look j)).imp (i.eq j)))
  apply D.allN
  let i := Num.norm (V.last A)
  apply D.iff (levelD w.up i)
  apply D.exN
  let j := Num.norm (V.last A.up)
  exact (j.lt (powD w.up.up)).and ((l.up.up.look j).eq i.up)

theorem windowD (x : Scalar X) (i : Num A I) (j : Num A J) :
    D A (fun z => Window (J z) (X (I z))) := by
  apply D.allR
  apply D.allR
  let u := (RV.view (V.last A)).up
  let v := RV.view (V.last A.up)
  exact (agreeD u v j.up.up).imp ((x i.up.up u).eq (x i.up.up v))

def moment (w l : N M) (F : Real M → N M) :=
  sigma (pow w) (fun i => times (F (sample (look l i))) (F (sample (look l i))))

theorem momentD (x : Scalar X) (i : Num A I) (w : Num A J) (l : Num A L) :
    Num A (fun z => moment (J z) (L z) (X (I z))) :=
  let j := Num.norm (V.last A)
  let p := x i.up (sampleD (l.up.look j))
  sigmaD (F:=fun z b => times (X (I z) (sample (look (L z) b)))
    (X (I z) (sample (look (L z) b)))) (powD w) (timesD p p)

def Budget (F : Real M → N M) (d n : N M) :=
  ∃ t, Window t F ∧ ∀ w l, t ≤ w → GoodList w l →
    stretch (moment w l F) (times n (fourthPower M)) ≤ stretch (pow w) (times n (ev d))

theorem budgetD (x : Scalar X) (d : N M) (i : Num A I) :
    D A (fun z => Budget (X (I z)) d (I z)) := by
  apply D.exN
  let j := Num.norm (V.last A)
  apply D.and (windowD x i.up j)
  apply D.allN
  apply D.allN
  let w := (Num.norm (V.last A.up)).up
  let l := Num.norm (V.last A.up.up)
  let y := i.up.up.up
  exact (j.up.up.le w).imp ((listD w l).imp
    ((stretchD (momentD x y w l) (timesD y (Num.const _))).le
      (stretchD (powD w) (timesD y (Num.const _)))))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
