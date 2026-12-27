import IU11122SplitPrefixes

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

variable {π : V.obj}

structure BoxFamily (V : ZFCModel.{0}) (Z J R W π d m h P : V.obj) : Prop where
  catalog : OpenCatalog V J
  lengths : LengthGraph V J h
  sched : Schedule V W π
  space : RecipeSpace V J R
  dy : Dyadic V d
  rows : V.Map P V.omega R
  budget : ∀ n, V.mem n V.omega → ClippedRecipe V Z π d m h n (V.app P n)

def Contributes (V : ZFCModel.{0}) (P n i z : V.obj) :=
  ∃ p, V.mem n V.omega ∧ V.atPair P n p ∧ V.atPair p i z ∧ z ≠ openPad V

theorem dContributes (V : ZFCModel.{0}) (P n i z : Nat) :
    V.D (fun a => Contributes V (a P) (a n) (a i) (a z)) := by
  unfold Contributes openPad
  repeat' first | apply D.atPair | apply D.some | apply D.both | apply D.neg | apply lifteq | apply liftatom | apply tIndex | apply tOrdered | apply tEmpty | apply tOmega

def TailChoice (V : ZFCModel.{0}) (P a i z : V.obj) :=
  (∃ n, ¬ V.mem n a ∧ Contributes V P n i z) ∨
    (z = openPad V ∧ ¬ ∃ n w, ¬ V.mem n a ∧ Contributes V P n i w)

theorem dTailChoice (V : ZFCModel.{0}) (P a i z : Nat) :
    V.D (fun e => TailChoice V (e P) (e a) (e i) (e z)) := by
  unfold TailChoice openPad
  repeat' first | apply dContributes | apply D.either | apply D.some | apply D.both | apply D.neg | apply D.atom | apply lifteq | apply tIndex | apply tOrdered | apply tEmpty

def TailRecipe (V : ZFCModel.{0}) (P a p : V.obj) :=
  ∀ i z, V.atPair p i z → TailChoice V P a i z

theorem dTailRecipe (V : ZFCModel.{0}) (P a p : Nat) :
    V.D (fun e => TailRecipe V (e P) (e a) (e p)) := by
  unfold TailRecipe
  repeat' first | apply dTailChoice | apply D.every | apply D.imp | apply D.atPair

variable (fam : BoxFamily V Z J R W π d M.val h P)
include fam

theorem BoxFamily.row (mn : V.mem n V.omega) : V.Map (V.app P n) V.omega J :=
  (fam.space _).mp (fam.rows.2 _ mn).1

theorem BoxFamily.active (co : Contributes V P n i z) :
    V.mem n V.omega ∧ V.mem z J ∧ V.app (V.app P n) i = z ∧ ClockSlot V π n i ∧ z ≠ openPad V := by
  obtain ⟨p,mn,e,f,nz⟩ := co
  have mp := fam.row mn
  rw [← map_at fam.rows e] at f
  have eq := map_at mp f
  have slot := ((clipped_recipe_iff (M:=M) (A:=⟨n,mn⟩) fam.dy mp fam.lengths).mp
    (fam.budget n mn)).2.2 i (pair_domain mp f).1 (by rw [eq]; exact nz)
  exact ⟨mn,(pair_domain mp f).2,eq,slot,nz⟩

theorem BoxFamily.tail (a : V.obj) :
    ∃ p s, V.Map p V.omega J ∧ TailRecipe V P a p ∧ Totals V h p s := by
  obtain ⟨r,rel⟩ := V.relate V.omega J (push P (V.env a)) (fun e =>
    TailChoice V (e 2) (e 3) (e 0) (e 1)) (dTailChoice V 5 6 0 1)
  change V.Rel V.omega J r (TailChoice V P a) at rel
  obtain ⟨p,mp,sel⟩ := select rel (by
    intro i _
    by_cases yes : ∃ n z, ¬V.mem n a ∧ Contributes V P n i z
    · obtain ⟨n,z,na,co⟩ := yes
      exact ⟨z,(fam.active co).2.1,.inl ⟨n,na,co⟩⟩
    exact ⟨_,pad_mem fam.catalog,.inr ⟨rfl,yes⟩⟩)
  obtain ⟨s,t⟩ := length_totals fam.lengths mp
  refine ⟨p,s,mp,?_,t⟩
  intro i z e
  rw [← map_at mp e]
  exact sel i (pair_domain mp e).1

theorem BoxFamily.read_tail (tail : TailRecipe V P a p) (mp : V.Map p V.omega J)
    (mi : V.mem i V.omega) (na : ¬V.mem n a) (co : Contributes V P n i z) :
    V.app p i = z := by
  rcases tail _ _ (mp.2 _ mi).2 with ⟨k,_,c⟩|⟨_,no⟩
  · have e := fam.sched.only (fam.active c).2.2.2.1 (fam.active co).2.2.2.1
    subst k
    exact (fam.active c).2.2.1.symm.trans (fam.active co).2.2.1
  exact (no ⟨_,_,na,co⟩).elim

end
end IU11122
