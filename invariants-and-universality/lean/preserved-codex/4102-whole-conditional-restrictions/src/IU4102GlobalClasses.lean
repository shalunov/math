import IU4102PositivePullback
import IU4102Bounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]
variable {w a L C E Q X R O θ P p j K m S U : V}

/-- The same internal injection carries each prefix class into a
class of the indicated intersection, including the empty intersection. -/
def PreservesClasses (Q a P θ K j m : V) : Prop :=
  graph j (el θ) (fun b => le b a) ∧ graph m (row Q a) (row Q a) ∧ inj m ∧
  ∀ U u, sub U θ → sup j U u → ∀ x y b c,
    val m x b → val m y c → meet P u x y → meet K U b c

theorem PreservesClasses.carriesClass (H : ZF V)
    (dom : internal (row Q a)) (move : PreservesClasses Q a P θ K j m)
    {u A : V} (hs : sub U θ) (uS : sup j U u) (cl : AtCut Q P a u A) :
    ∃ D, cls (row Q a) (meet K U) D ∧ emb (el A) (el D) := by
  obtain ⟨x,hx,clx⟩ := cl
  obtain ⟨y,xy⟩ := total move.2.1 hx
  obtain ⟨B,b⟩ := dom
  obtain ⟨D,eD⟩ := sep H B (meet K U y) (meetF 1 2 3 0) (push K (push U fun _ => y))
    (by intro; simp only [meetS,push])
  have d (v : V) : v ∈ D ↔ row Q a v ∧ meet K U y v :=
    (eD v).trans (and_congr_left fun _ => b v)
  have mv : ∀ z v, z ∈ A → val m z v → v ∈ D := fun z v hz zv => (d v).mpr
    ⟨(typed move.2.1 zv).2,move.2.2.2 U u hs uS _ _ _ _ xy zv ((clx z).mp hz).2⟩
  obtain ⟨r,gr,er⟩ := restrictGraph (C := el A) (D := el D) H move.2.1
    ⟨A,fun _ => Iff.rfl⟩ (fun z hz => ((clx z).mp hz).1) mv
  exact ⟨D,⟨y,(typed move.2.1 xy).2,d⟩,r,gr,fun x y z l k =>
    move.2.2.1 x y z ((er x z).mp l).2 ((er y z).mp k).2⟩

theorem PreservesClasses.allTails (H : ZF V) (ha : ord a)
    (dom : internal (row Q a)) (G : PrefixGeometry Q a P) (lo : Attained Q P a)
    (move : PreservesClasses Q a P θ K j m) :
    ∀ U, sub U θ → ∃ u d, sup j U u ∧ tail u a d ∧ carries Q a K U (row Q d) := by
  intro U hs
  obtain ⟨u,uS,su⟩ := supExists H ha move.1 U
  obtain ⟨d,td⟩ := tailExists H u ha
  obtain ⟨A,ac,low⟩ := lowerTail H G (leOfSub H (ordSup ha move.1 uS) ha su) lo td
  obtain ⟨D,dc,toD⟩ := move.carriesClass H dom hs uS ac
  exact ⟨u,d,uS,td,D,dc,compose H low toD⟩

#print axioms PreservesClasses.carriesClass
#print axioms PreservesClasses.allTails
end IU4102.Native
