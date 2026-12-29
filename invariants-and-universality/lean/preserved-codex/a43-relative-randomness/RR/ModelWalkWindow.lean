import RR.ModelWalkSum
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
def weight (w l : N M) (F : Real M → N M) :=
  sigma (pow w) (fun i => F (sample (look l i)))
def dev (w l : N M) (F : Real M → N M) :=
  let m := pow w
  let y := weight w l F
  cut (times (times m m) (moment w l F)) (times m (times y y))
def radiusSq (m B : N M) := times (times m m) (times m (times B B))

theorem weightD (x : Scalar X) (i : Num A I) (w : Num A J) (l : Num A L) :
    Num A (fun z => weight (J z) (L z) (X (I z))) :=
  sigmaD (F:=fun z b => X (I z) (sample (look (L z) b))) (powD w)
    (x i.up (sampleD (l.up.look (Num.norm (V.last A)))))

theorem devD (x : Scalar X) (i : Num A I) (w : Num A J) (l : Num A L) :
    Num A (fun z => dev (J z) (L z) (X (I z))) :=
  let m := powD w
  let y := weightD x i w l
  (timesD (timesD m m) (momentD x i w l)).cut (timesD m (timesD y y))

theorem dev_eq (u : Measured F) (h : GoodList n i) :
    dev n i F = variance (⟨n,i,h⟩ : Coins (pow n)) F := by
  let c : Coins (pow n) := ⟨n,i,h⟩
  change cut (times (times (pow n) (pow n)) (dot c F F))
    (times (pow n) (times (mass c F) (mass c F))) = _
  rw [←var_eq c u,cut_plus]

def Mix (F H : Real M → N M) (d B n : N M) :=
  ∃ t, Window t H ∧ ∀ w l, t ≤ w → GoodList w l →
    weight w l H = times (volume (eight (pow d)) n) (weight w l F) ∧
    stretch (dev w l H) (times n (fourthPower M)) ≤
      stretch (radiusSq (pow w) B) (times n (ev d))

theorem mixD (u : Measured F) (x : Scalar X) (d B : N M) (i : Num A I) :
    D A (fun z => Mix F (X (I z)) d B (I z)) := by
  apply D.exN
  let j := Num.norm (V.last A)
  apply D.and (windowD x i.up j)
  apply D.allN
  apply D.allN
  let w := (Num.norm (V.last A.up)).up
  let l := Num.norm (V.last A.up.up)
  let y := i.up.up.up
  let m := powD w
  let f := weightD (X:=fun _ => F) (fun _ a => u a) y w l
  let q := timesD (timesD m m) (timesD m (Num.const (times B B)))
  exact (j.up.up.le w).imp ((listD w l).imp
    (((weightD x y w l).eq (timesD (volumeD (Num.const _) y) f)).and
      ((stretchD (devD x y w l) (timesD y (Num.const _))).le
        (stretchD q (timesD y (Num.const _))))))

end Energy

end Shift
end Lottery
end Listing
end RR.Internal
