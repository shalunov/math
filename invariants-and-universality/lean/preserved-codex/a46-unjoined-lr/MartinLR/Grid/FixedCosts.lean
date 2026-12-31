import MartinLR.Grid.Producer
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 300000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

variable {C : Course M}

namespace Catalogue
variable (H : Catalogue w) {D A₀ T T' : Real M} {L J : Fn M}

/-- Printed clause (1) with fixed length-indexed costs. The dyadic
integer B_n is represented by exponent b n. Q_n has numerator Q n and
denominator 2^(u n), allowing a different exponent at every length. -/
def Coverage (X A₀ T D : Real M) (clock b Q u : Fn M) :=
  ∀ n, 0 < n → n ≤ clock n ∧ b n ≤ n ∧
    H.admits X A₀ T n (b n) (clock n) (Cyl D n) ∧
    ∀ j, j ≤ n → pow (u n)*count (H.allTimes X A₀ T n j) ≤ Q n*(pow j*pow j)

def scaledCost (Q u : Fn M) (r n : N M) := Clock.units r (u n)*Q n

/-- Printed clause (2). The finite inequality is just multiplication
by both denominators. The system must have the budget on every tape. -/
def WeightedCost (w X : Real M) (b Q u : Fn M) :=
  ∀ P : Weighted.Table M, Weighted.Effective w P →
    (∀ Z, Weighted.Semimeasure (join w Z) (fun n s => P (Cyl Z n) s)) →
    ∃ c, ∀ m s r, (∀ n, n < m → u n ≤ r) →
      sigma m (fun n => P (Cyl X n) s*(pow r*pow (b n) + scaledCost Q u r n))
        ≤ c*pow s*pow r

theorem scaledIn (a : Inside f) (b : Inside g) (r : N M) : Inside (scaledCost f g r) := by
  have d : Inside (Clock.units r) := (powerPC (o:=Null M) ((kon r).cut ident)).1
  exact fnProd (fnComp d b) a

theorem fixed {H : Catalogue w} {clock b Q u : Fn M}
    (bi : Inside b) (qi : Inside Q) (ui : Inside u)
    (admitWord : H.Coverage X A₀ T D clock b Q u)
    (weighted : WeightedCost w X b Q u) :
    H.Inputs X A₀ T D clock := by
  intro P h a
  obtain ⟨c,v⟩ := weighted P h a
  refine ⟨c,fun m => ?_⟩
  obtain ⟨r,d⟩ := finite_bound ui m
  refine ⟨pow r,b,scaledCost Q u r,pow_pos _,bi,scaledIn qi ui r,?_,fun s => v m s r d⟩
  intro n y z
  obtain ⟨l,t,w,g⟩ := admitWord n y
  refine ⟨l,t,w,fun j e => ?_⟩
  have eq := Clock.units_eq (d n z)
  let k := count (H.allTimes X A₀ T n j)
  let p := pow j*pow j
  calc
    pow r*k = Clock.units r (u n)*(pow (u n)*k) := by rw [←eq];grind
    _ ≤ Clock.units r (u n)*(Q n*p) := mul_lle _ (g _ e)
    _ = scaledCost Q u r n * p := by unfold scaledCost;grind

theorem integral {H : Catalogue w} {clock b Q : Fn M}
    (bi : Inside b) (qi : Inside Q)
    (cover : ∀ n, 0 < n → n ≤ clock n ∧ b n ≤ n ∧
      H.admits X A₀ T n (b n) (clock n) (Cyl D n) ∧
      ∀ j, j ≤ n → count (H.allTimes X A₀ T n j) ≤ Q n*(pow j*pow j))
    (weighted : ∀ P : Weighted.Table M, Weighted.Effective w P →
      (∀ Z, Weighted.Semimeasure (join w Z) (fun n s => P (Cyl Z n) s)) →
      ∃ c, ∀ m s, sigma m (fun n => P (Cyl X n) s*(pow (b n)+Q n)) ≤ c*pow s) :
    H.Inputs X A₀ T D clock := by
  intro P h a
  obtain ⟨c,v⟩ := weighted P h a
  refine ⟨c,fun m => ⟨1,b,Q,one_pos,bi,qi,?_,?_⟩⟩
  · intro n y _
    obtain ⟨l,t,w,g⟩ := cover n y
    refine ⟨l,t,w,fun j e => ?_⟩
    rw [show ∀ x : N M, 1*x = x from fun _ => by grind]
    exact g _ e
  intro s
  simp only [expense,show ∀ x : N M, 1*x = x from fun _ => by grind,
    show ∀ x : N M, x*1 = x from times_one]
  exact v _ _
end Catalogue
end Schedule.Replay
end MartinLR.Grid
