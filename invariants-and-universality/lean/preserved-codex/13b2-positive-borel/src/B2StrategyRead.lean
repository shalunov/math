import B2StrategyTable
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

def seenLength (V : ZFCModel.{0}) (r : Bool) (n : V.obj) :=
  if r then V.succ n else n

def causalTable (V : ZFCModel.{0}) (r : Bool) (f : V.obj) :=
  V.Map f (C V) (C V) ∧ ∀ n, V.mem n V.omega →
    ∀ x y, V.mem x (C V) → V.mem y (C V) → MatchesWord V x y (seenLength V r n) →
      (V.mem n (V.app f x) ↔ V.mem n (V.app f y))

variable {r : Bool}

theorem seenLength.mem :
    V.mem u (seenLength V r k) ↔ V.mem u k ∨ (r = true ∧ u = k) := by
  cases r
  · simp [seenLength]
  simp [seenLength,V.mem_succ]

theorem seesPrefix.matched (p : seesPrefix V r k x u) (q : seesPrefix V r k y u) :
    MatchesWord V x y (seenLength V r k) := by
  intro j m
  have b := seenLength.mem.mp m
  exact ((p j).trans (and_iff_left b)).symm.trans ((q j).trans (and_iff_left b))

theorem seesPrefix.move (p : seesPrefix V r k x u)
    (m : MatchesWord V x y (seenLength V r k)) : seesPrefix V r k y u := by
  intro j
  exact (p j).trans (and_congr_left fun v => m _ (seenLength.mem.mpr v))

theorem tableBit.move (m : MatchesWord V x y (seenLength V r k)) :
    tableBit V r T k x ↔ tableBit V r T k y := by
  exact ⟨fun ⟨u,p,b⟩ => ⟨u,p.move m,b⟩,fun ⟨u,q,b⟩ => ⟨u,q.move (bits_symm m),b⟩⟩

def playsTable (V : ZFCModel.{0}) (r : Bool) (T x y : V.obj) :=
  ∀ n, V.mem n V.omega → (V.mem n y ↔ tableBit V r T n x)

theorem playsTable.unique (p : playsTable V r T x y) (q : playsTable V r T x u)
    (a : V.mem y (C V)) (b : V.mem u (C V)) : y = u := by
  apply V.laws.ext
  intro i
  exact ⟨fun t => (q i ((V.laws.power_spec _ _).mp a _ t)).mpr
    ((p i ((V.laws.power_spec _ _).mp a _ t)).mp t),
    fun t => (p i ((V.laws.power_spec _ _).mp b _ t)).mpr
      ((q i ((V.laws.power_spec _ _).mp b _ t)).mp t)⟩

end IU13B2.Dyadic.InternalTree.Loom
