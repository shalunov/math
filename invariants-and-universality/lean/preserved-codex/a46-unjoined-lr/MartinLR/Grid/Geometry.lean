import MartinLR.Grid.History
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Plan
open Computes
variable (p : Plan M)
def bits := 14*p.s + p.layout.depth * p.logFan
def drawBits := (8*p.s + p.logFan) + p.bits

theorem grid_size : p.layout.size = pow p.bits := by
  change pow (14*p.s) * volume (pow p.logFan) p.layout.depth = _
  rw [volume_pow,mul_eq,←powPlus];rfl

theorem sample_bits : p.layout.atoms = pow p.drawBits := by
  unfold Layout.atoms
  rw [grid_size,drawBits,powPlus,powPlus];rfl

theorem experiment_bits : volume p.layout.atoms p.trials = pow (p.trials*p.drawBits) := by
  rw [sample_bits,volume_pow];rfl

theorem long_split : p.r ≤ p.bits :=
  slack (14*p.id+13*p.r+14*p.h+140 + p.layout.depth*p.logFan)
    (by unfold bits s;grind)
end Plan

namespace Schedule
open Computes RR.Internal.Cubical
variable {p r h s e : N M} {X Z : Real M}

def childPlan (i r h : N M) : Plan M :=
  let s := i+r+h+10
  ⟨i,r,h,24*s + pow (36*s) + 4⟩
def lanes (s : N M) := pow (24*s)
def steps (s : N M) := pow (36*s)
def span (s : N M) := 2*lanes s*pow (S (steps s))

theorem arity (i r h : N M) :
    let p := childPlan i r h
    p.layout.fan = 4*span p.s := by
  let s := i+r+h+10
  change pow (24*s+pow (36*s)+4) = 4*(2*pow (24*s)*pow (S (pow (36*s))))
  rw [powPlus,powPlus,twoS,show (4:N M) = S 3 from rfl,twoS,pow3,succ_add]
  grind

theorem depthPC {o I R H : Fn M} (i : Computes o I) (r : Computes o R) (h : Computes o H) :
    Computes o (fun z => (childPlan (I z) (R z) (H z)).bits) := by
  have s := ((i.add r).add h).add (kon 10)
  have a := ((mulPC (kon 24) s).add (powerPC (mulPC (kon 36) s))).add (kon 4)
  have d := mulPC (powerPC (mulPC (kon 8) s)) (powerPC a)
  exact (mulPC (kon 14) s).add (mulPC d a)

theorem exponentPC (o : Fn M) :
    ∃ f : Fn M, Computes o f ∧ ∀ i, RootExponent (S i) (f i) := by
  let P := fun i m : N M => pow m ≤ S i ∧ S i < pow (S m)
  have h : Check o (fun z => P (lo z) (hi z)) :=
    (Check.le (powerPC ident.right) ident.left.succ).both
      (Check.lt ident.left.succ (powerPC ident.right.succ))
  have v (i : N M) : ∃ m, P i m := by
    obtain ⟨_,m,a,b,_⟩ := root_exponent (k:=S i) (ltS.mpr (zle _))
    exact ⟨m,a,b⟩
  obtain ⟨f,u,z⟩ := choose_check (P:=P) h v
  exact ⟨_,(mulPC (kon 4) u.succ).add (kon 4),fun i => ⟨f i,(z i).1,(z i).2,rfl⟩⟩

def boundary (a b j : N M) := a*pow b+j
def live (Z : Real M) (d a b j : N M) :=
  j < pow b ∧ boundary a b j ≤ rank Z (d+b)
def stop (Z : Real M) (d a b : N M) := cut (rank Z (d+b)) (a*pow b)

theorem bound_start (a b : N M) : boundary a b 0 = a*pow b := p0 _
theorem bound_step (a b j : N M) : boundary a b (S j) = S (boundary a b j) := ps _ _
theorem bound_end (a b : N M) : boundary a b (pow b) = S a * pow b :=
  (timesS a _).symm

theorem split_before (a b j k : N M) (h : j < k) :
    S (boundary a b j) ≤ boundary a b k := by
  rw [←bound_step]
  exact add_bound (refl _) (Sle.mpr h)

theorem live_iff (z : a ≤ rank Z d) (b j : N M) :
    live Z d a b j ↔ j < pow b ∧ j ≤ stop Z d a b := by
  have p : a*pow b ≤ rank Z (d+b) := by
    rw [←mul_eq,power_right]
    exact (rankLe _ _ _ _).mpr z
  obtain ⟨k,e⟩ := apart p
  rw [live,boundary,stop,e,cut_plus,plus_eq]
  exact and_congr_right fun _ => ⟨fun h => by grind only, fun h => add_bound (refl _) h⟩

theorem complete (z : a < rank Z d) (b : N M) :
    ∀ j, j < pow b → live Z d a b j ∧ S (boundary a b j) ≤ rank Z (d+b) := by
  have p : boundary a b (pow b) ≤ rank Z (d+b) := by
    rw [bound_end,←mul_eq,power_right]
    exact (rankLe _ _ _ _).mpr (Sle.mpr z)
  intro j hj
  have v := ll (split_before _ _ _ _ hj) p
  exact ⟨⟨hj,le_of_lt (Sle.mp v)⟩,v⟩

theorem terminal (g : rank Z d = a) (b : N M) :
    let j := stop Z d a b
    j < pow b ∧ boundary a b j = rank Z (d+b) ∧
    (∀ k, k < j → S (boundary a b k) ≤ rank Z (d+b)) ∧
    ∀ k, j < k → ¬live Z d a b k := by
  have p : a*pow b ≤ rank Z (d+b) := by
    rw [←mul_eq,power_right,←g]
    exact rankLower _ _ _
  obtain ⟨k,e⟩ := apart p
  have eq : stop Z d a b = k := by rw [stop,e,cut_plus]
  have t : boundary a b k = rank Z (d+b) := e.symm
  have j : k < pow b := by
    have v := rank_grow Z (n:=d) (a:=S a) (by rw [g];exact next _) b
    have w : rank Z (d+b) < boundary a b (pow b) := by
      rw [bound_end,←mul_eq,power_right]
      exact v
    rw [←t,boundary,boundary] at w
    grind only
  dsimp only
  rw [eq]
  refine ⟨j,t,fun i z => ll (split_before _ _ _ _ z) (Or.inl t),fun i z v => ?_⟩
  have w := ((live_iff (Or.inl g.symm) b i).mp v).2
  rw [eq] at w
  exact nlt w z

theorem active_iff (c : ∀ d a, (∃ s, First X e d a s) ↔ a ≤ rank Z d) (v : a ≤ rank Z d)
    (b j : N M) (k : j < pow b) :
    (∃ s, First X e (d+b) (boundary a b j) s) ↔ j ≤ stop Z d a b := by
  rw [c]
  exact ⟨fun h => ((live_iff v b j).mp ⟨k,h⟩).2,
    fun h => ((live_iff v b j).mpr ⟨k,h⟩).2⟩

end Schedule

end MartinLR.Grid
