import Directed.Joint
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


theorem joined_twice (B X W : Real M) :
    degree (join (join B X) (join B W)) = degree (join B (join X W)) := by
  have v : degree (join B B) = degree B :=
    (degree_eq _ _).mpr ⟨join_le (TLe.refl _) (TLe.refl _),join_l _ _⟩
  exact (interchange B X B W).trans (join_eq_degree v rfl)

theorem associated (B X W : Real M) :
    degree (join (join B X) W) = degree (join B (join X W)) := by
  apply (degree_eq _ _).mpr
  exact ⟨join_le (join_le (join_l _ _) ((join_l _ _).trans (join_r _ _)))
      ((join_r _ _).trans (join_r _ _)),join_le ((join_l _ _).trans (join_l _ _))
      (join_le ((join_r _ _).trans (join_l _ _)) (join_r _ _))⟩

theorem Edge.raised (h : High J P C) (e : Edge J C (join P R) X W)
    (p : J (join B X) = J X) (q : J (join B W) = J W) :
    Edge J C (join P R) (join B X) (join B W) := by
  have l := e.1.1.trans (join_r B _)
  have t := p.trans e.1.2.1
  have r := joined_twice B X W
  have y := (associated B X (join P R)).trans
    ((join_congr B e.1.2.2).trans r.symm)
  have z := (associated B W (join P R)).trans
    ((join_congr B e.2.1.2.2).trans r.symm)
  refine ⟨⟨l,t,y⟩,⟨e.2.1.1.trans (join_r _ _),q.trans e.2.1.2.1,z⟩,?_⟩
  intro a
  exact h.omits l t ((((join_r _ _).trans (join_r _ _)).trans ((degree_eq _ _).mp y).1).trans
    (join_le (TLe.refl _) ((degree_eq _ _).mp a).2))

namespace Design
variable {d : Design M} {s₀ : Seed M}

/-- The alarm records the specific inactive test at the *larger*
oracles. It is stated directly in terms of program trials. -/
def Alarm (d : Design M) (P X W : Real M) (s : Seed M) :=
  ∃ n b, (b = 0 ∨ b = 1) ∧ ask s n ≠ b ∧
    ∃ h, TLe h (join P (d.root s)) ∧ Sample P (d.sampler (cp n b)) h ∧
    ∃ a c, ¬AE (fun E => ¬Trial (Difference (d.prime (cp n b)) h) X W a c E)

theorem tagged_above (ad : AD M) (r : MartinLof P (d.root s₀)) (a : d.Active s₀)
    (x : TLe (leftAt s₀ i) X) (w : TLe (d.rightAt s₀ j) W) (e : ¬d.Alarm P X W s₀) :
    Tagged d P (join P (d.root s₀)) X W s₀ := by
  intro n b u
  constructor
  · intro l
    exact not_not.mp fun q => e ⟨n,b,u,q,(spec_programs ad).mp l⟩
  intro p
  rw [←p]
  exact spec_mono (TLe.refl _) x w (active_test r a i j n)

theorem tagged_below (ad : AD M) (r : MartinLof P (d.root s₀)) (a : d.Active s₀)
    (x : TLe (leftAt s₀ i) X) (w : TLe (d.rightAt s₀ j) W) (e : ¬d.Alarm P X W s₀) :
    Tagged d P (join P (d.root s₀)) (leftAt s₀ i) (d.rightAt s₀ j) s₀ := by
  intro n b u
  exact ⟨fun t => (tagged_above ad r a x w e n b u).mp (spec_mono (TLe.refl _) x w t),
    fun p => by rw [←p];exact active_test r a i j n⟩

theorem Chart.raised_read (c : d.Chart s₀) (ad : AD M) (h : High J P C)
    (v : d.Valid s₀) (p : TLe C s₀.base) (a : d.Active s₀) (w : d.Coherent J P s₀)
    (x : J (join B (leftAt s₀ i)) = J (leftAt s₀ i))
    (y : J (join B (d.rightAt s₀ j)) = J (d.rightAt s₀ j)) :
    let U := join B (leftAt s₀ i)
    let V := join B (d.rightAt s₀ j)
    Edge J C (join P (d.root s₀)) U V ∧
    (d.Alarm P U V s₀ ∨ d.Common s₀ i j ∨
      d.Original J P C s₀ i j ∧ d.decode J P C U V = some (d.report s₀ i j)) := by
  obtain ⟨⟨r,t⟩,l,u⟩ := w
  have e := c.edge h v p ((l i).trans t) ((u j).trans t)
  have f := e.raised h x y
  refine ⟨f,or_iff_not_imp_left.mpr fun g => or_iff_not_imp_left.mpr fun m => ?_⟩
  have n : d.Original J P C s₀ i j :=
    ⟨v,r,p,t,e,⟨join_l _ _,join_l _ _,fun Z b c => not_not.mp fun z => m ⟨Z,b,c,z⟩⟩,
      tagged_below ad r a (join_r _ _) (join_r _ _) g⟩
  exact ⟨n,(decode_spec h).mpr ⟨s₀,i,j,
    ⟨n,f,tagged_above ad r a (join_r _ _) (join_r _ _) g,join_r _ _,join_r _ _⟩,rfl⟩⟩
end Design

end Directed
