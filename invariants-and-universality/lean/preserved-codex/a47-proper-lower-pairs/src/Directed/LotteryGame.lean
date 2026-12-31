import Directed.PrefixSample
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

def draw (p : N M) (X : Real M) := IU823FO.look (hi p) (Cyl X (lo p))

def misses (p : N M) (y x : Real M) := ¬panel (draw p x) y

def legal (n p : N M) :=
  ∀ y, stretch (size (misses p y) (lo p)) (S (S n)) < pow (lo p)

def offered (p q : N M) := ∃ X, draw p X = q

def rule (D₀ : FullClass M) (p q : Fn M) :=
  (∀ i, legal i (p i)) ∧ ((∀ i, offered (p i) (q i)) → D₀ (rejects q))

theorem drawD (a : Num A p) (t : RV A x) :
    Num A (fun z => draw (p z) (x z)) := a.hi.look (cylD t a.lo)

theorem missesR (p : N M) (Y : Real M) : Region M (misses p Y) :=
  fun x => (panelD (drawD (Num.const _) x) (RV.const _)).neg

theorem missesL (p : N M) (Y : Real M) : Local (lo p) (misses p Y) := by
  intro x y e
  unfold misses draw
  rw [cyl_eq e]
  exact id

set_option maxHeartbeats 60000 in
theorem missSizeD (b : Num A p) (y : RV A x) :
    Num A (fun z => size (misses (p z) (x z)) (lo (p z))) :=
  Predictor.measureD (P:=fun z => misses (p z) (x z)) b.lo
    (panelD (drawD b.up.up (RV.view (V.last A.up))) y.up.up).neg

set_option maxHeartbeats 60000 in
theorem coveredD (i : Num A q) (b : Num A p) (y : RV A x) :
    D A (fun z => stretch (size (misses (p z) (x z)) (lo (p z))) (S (S (q z))) < pow (lo (p z))) :=
  (stretchD (missSizeD b y) i.s.s).lt (stretchD (Num.const 1) b.lo)

set_option maxHeartbeats 60000 in
theorem legalD (i : Num A q) (b : Num A p) : D A (fun a => legal (q a) (p a)) :=
  allR (r:=fun z y => stretch (size (misses (p z) y) (lo (p z))) (S (S (q z))) < pow (lo (p z)))
    (coveredD i.up b.up (RV.view (V.last A)))

theorem offeredD (i : Num A p) (j : Num A q) :
    D A (fun a => offered (p a) (q a)) := by
  apply D.exR
  exact (drawD i.up (RV.view (V.last _))).eq j.up

theorem ruleD (a : classD D₀) : PayDef M (rule D₀) := by
  intro Γ A G H v w
  let p := FnV.rd v
  let q := FnV.rd w
  let i := Num.norm (V.last A)
  apply D.and
  · apply D.allN
    exact legalD i (p.up.call i)
  apply D.imp
  · apply D.allN
    exact offeredD (p.up.call i) (q.up.call i)
  have d : Coded (fun _ => D₀) := fun _ b => a b
  apply evaluation (F:=fun _ => D₀) (Z:=fun z => rejects (val M (H z))) d
    (RV.const (IU8114.sample 0))
  · intro z
    exact rejectsR (fnVal _ _)
  exact rejectsD q.up.up (RV.view (V.last _))

end Game

end Observation

end Directed
