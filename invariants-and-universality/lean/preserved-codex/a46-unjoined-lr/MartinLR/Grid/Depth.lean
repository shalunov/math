import MartinLR.Grid.Positive
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 295000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Replay
open Walk Computes RR.Internal.Cubical
variable {X Y Z w U K : Real M} {e s r p : N M} {o B V F G H R : Fn M}

open MartinLR.Hyp Engine
variable {P : Engine M} {δ : Fn M} {β ρ h : N M}

theorem earlier_trans (u : Before d a p b) (v : Before p b m c) : Before d a m c := by
  have g := stretch_mono m u
  rw [stretch_swap a p m,stretch_swap b d m] at g
  have l := ll g (stretch_mono d v)
  rw [stretch_swap c p d] at l
  exact (total _ _).resolve_right fun z => nlt l (stretch_lt p z)
theorem earlier_eq (a b : N M) : Before a b a b := refl _
theorem scaled (d a b : N M) :
    Before d a (d+b) (a*pow b) ∧ Before (d+b) (a*pow b) d a := by
  unfold Before
  rw [←mul_eq,power_right,←plus_eq,stretch_assoc,stretch_swap a d b]
  exact ⟨refl _,refl _⟩

def Infinite (K : Real M) (β : N M) := ∀ n, ∃ i, n < i ∧ Cut.below K β i

theorem infiniteD {I : Γ → N M} (K : Real M) (i : Num A I) :
    D A (fun z => Infinite K (I z)) :=
  D.allN (D.exN (((Num.norm (V.last A)).up.lt (Num.norm (V.last A.up))).and
    (Cut.belowD (RV.const K) i.up.up (Num.norm (V.last A.up)))))

theorem infinite_next (u : Full K) (v : Infinite K β) (l : Cut.Last K β i) :
    Infinite K (S i) := by
  intro n
  obtain ⟨j,h,t⟩ := v (n+i)
  refine ⟨_,llt (leP _ _) h,?_⟩
  exact ((Cut.last_spec u l j).mp t).resolve_left
    (fun e => ne_of_lt (llt (leQ _ _) h) e.symm)

def Deep (K : Real M) (p r h c : N M) :=
  Walk.height c = h ∧ (p+r ≤ dep c ∨ (p ≤ dep c ∧ r ≤ Walk.exponent c ∧ Infinite K (Walk.cutOf c)))

theorem deepD {I : Γ → N M} (K : Real M) (p r h : N M) (c : Num A I) :
    D A (fun z => Deep K p r h (I z)) :=
  (c.hi.hi.hi.hi.eq (Num.const _)).and (((Num.const _).le c.hi.hi.lo).or
    (((Num.const _).le c.hi.hi.lo).and (((Num.const _).le c.hi.lo).and (infiniteD K c.lo))))

theorem Deep.leaf (u : Full K) (v : Deep K p r h c) (e : Walk.cutOf c = S 0) : p+r ≤ dep c := by
  rcases v.2 with t|⟨_,_,z⟩
  · exact t
  rw [e] at z
  obtain ⟨j,_,b⟩ := z 0
  exact False.elim (u.2.2 _ (Cut.before.mp b))

theorem Deep.child (u : Full K) (v : Deep K p r h c) (l : Cut.Last K (Walk.cutOf c) (hi (pred y)))
    (i) : Deep K p r h (Walk.child c i y) := by
  simp only [Deep,Walk.child,Walk.node,dep,Walk.exponent,Walk.height,Walk.cutOf,lo_cp,hi_cp]
  refine ⟨v.1,?_⟩
  rcases v.2 with t|⟨a,b,z⟩
  · exact .inl t
  exact .inr ⟨a,ll b (ll (leP _ _) (leP _ _)),infinite_next u z l⟩

theorem Deep.split (v : Deep K p r h c) (i j y) :
    Deep K p r h (Walk.part (Walk.frame c i j) y) := by
  simp only [Deep,Walk.part,Walk.frame,Walk.node,dep,Walk.bits,Walk.height,Walk.cutOf,lo_cp,hi_cp]
  refine ⟨v.1,.inl ?_⟩
  rcases v.2 with t|⟨a,b,_⟩
  · exact ll t (leP _ _)
  exact add_bound a (ll b (childPlan i (Walk.exponent c) (Walk.height c)).long_split)

def Preserves (x y : N M) := lo x ≤ lo y ∧ hi (hi x) = hi (hi y)
theorem unchanged (x : N M) : Preserves x x := ⟨refl _,rfl⟩
theorem advancing (x : N M) : Preserves x (Walk.advance x) := by
  simp only [Preserves,Walk.advance,lo_cp,hi_cp]
  exact ⟨le_of_lt (next _),trivial⟩
theorem reserving (K : Real M) (b ρ x : N M) :
    Preserves x (restack (reserveOp K) b ρ x) := by
  simp only [Preserves,restack,reserve_at,reserve,lo_cp,hi_cp]
  exact ⟨refl _,trivial⟩
end Schedule.Replay
end MartinLR.Grid
