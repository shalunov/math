import Directed.EnergyBound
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


namespace Predictor
open RR.Internal.Consumer RR.Internal.Reading Labels MaskRead
variable {D : Real M → Prop} {F : Real M → Real M}
variable {b₀ : N M}
set_option maxHeartbeats 1400000
variable {T : N M → Real M → Real M}

def within (f : Fn M) (i e m j : N M) (x : Real M) :=
  boundedCost f j i (viewAt f j i x) x m e

theorem withinD (h : Inside f) (i e m : N M) : ChoiceDef M (within f i e m) :=
  fun j x => boundedCostD h j (Num.const _) (viewD h j (Num.const _) x) x (Num.const _) (Num.const _)

/-- Divergence in probability at deterministic internal levels. For
every budget e and error 2^(-b), there is a fixed source depth where
the product exceeds 2^e outside this error for every sufficiently
accurate observation. -/
theorem energy_growth (ad : AD M) (g : FamilyD M T) (h : Inside f) (a : Fits f k T)
    (v : i < k) (u : ∀ Y, AE (fun x => T i x ≠ Y)) (e b₀ : N M) :
    ∃ m r, m ≤ r ∧ ∀ j, r ≤ j → Thin (within f i e m j) b₀ := by
  obtain ⟨m,r,y,d⟩ := density_growth ad g h a v u (plus (S (S b₀)) e) (S b₀)
  refine ⟨m,plus r (S b₀),ll y (leP _ _),fun j t => ?_⟩
  have x := ll (leP _ _) t
  have s := cheaper (a j) (monoS (ll (leQ _ _) t))
  have o := overshoot_bound h (ll (ll y x) (leP _ _)) i e (S (S b₀)) (S (lastWord j))
  apply ((d j x).either (s.either o)).sub
  intro z q
  apply or_iff_not_imp_left.mpr
  intro l
  apply or_iff_not_imp_left.mpr
  intro p
  have w : viewAt f j i z ≤ lastWord j := by
    rw [(not_not.mp p) i v]
    exact level_le _ _ ⟨_,rfl⟩
  exact ⟨_,ltS.mpr w,rfl,q,l⟩

def finiteEnergy (f : Fn M) (i e : N M) (x : Real M) :=
  ∀ m, ∃ r, ∀ j, r ≤ j → within f i e m j x

theorem finiteEnergyD (h : Inside f) : Requests M (finiteEnergy f) := by
  intro Γ A _ _ _ i e x
  apply IU823FO.D.allN
  apply IU823FO.D.exN
  apply IU823FO.D.allN
  let m := (Num.norm (V.last A)).up.up
  let n := (Num.norm (V.last A.up)).up
  let j := Num.norm (V.last A.up.up)
  exact (n.le j).imp (boundedCostD h j i.up.up.up (viewD h j i.up.up.up x.up.up.up)
    x.up.up.up m e.up.up.up)

theorem finiteEnergy_null (ad : AD M) (g : FamilyD M T) (h : Inside f) (a : Fits f k T)
    (v : i < k) (u : ∀ Y, AE (fun x => T i x ≠ Y)) (e : N M) :
    AE (fun x => ¬finiteEnergy f i e x) := by
  intro b
  obtain ⟨m,r,_,s⟩ := energy_growth ad g h a v u e (S b)
  let P := fun j => within f i e m (plus r j)
  have p : ChoiceDef M P := fun j x => withinD h i e m ((Num.const r).add j) x
  apply (eventually_thin ad p (fun j => s _ (leP _ _))).sub
  intro x t
  obtain ⟨j,q⟩ := not_not.mp t m
  exact ⟨j,fun n l => q _ (ll l (leQ _ _))⟩

end Predictor

end Directed
