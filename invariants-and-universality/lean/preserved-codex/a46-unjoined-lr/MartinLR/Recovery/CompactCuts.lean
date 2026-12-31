import MartinLR.Recovery.Continuity
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal (Coherent quoteD limitD)
open FirstJump.Majorants.Internal.L2
variable {f : Fn M} {W₀ : Γ → Fn M} {a d q p l : N M} {L : Γ → N M}

theorem compact_cut (d : ChoiceDef M F) (e : nested F) (z : UniformRows F (Kept U j))
    (h : ∀ x, Kept U j x → ∃ n, F n x) : ∃ n, ∀ x, Kept U j x → F n x := by
  let T := fun n x => ∀ y, Agree x y n → Kept U j y → F n y
  have t : ChoiceDef M T := by
    intro Γ A n x v b
    apply allR
    let y := RV.view (V.last A)
    exact (agreeD b.up y v.up).imp
      ((openD (RV.const _) (Num.const _) y).neg.imp (d v.up y))
  have l (n) : Local n (T n) := fun _ _ u r y v =>
    r y (fun i a => (u _ a).trans (v _ a))
  have g (i n) (u : i ≤ n) (x) (r : T i x) : T n x :=
    fun y b w => e u y (r y (b.mono u) w)
  have v (x) : ∃ n, T n x := by
    by_cases w : OpenAt U j x
    · obtain ⟨n,r⟩ := openO _ _ _ w
      exact ⟨n,fun y b c => (c (r y b)).elim⟩
    obtain ⟨n,r⟩ := h x w
    obtain ⟨i,q⟩ := z n
    exact ⟨plus n i,fun y b c => e (leP ..) y ((q x y w c (b.mono (leQ ..))).mp r)⟩
  obtain ⟨n,r⟩ := bounded_stage t l g v
  exact ⟨n,fun x => r x x (fun _ _ => rfl)⟩

def Smooth (f : Fn M) (K : Real M → Prop) :=
  ∀ a k, ∃ n, ∀ x y, K x → K y → Agree x y n →
    ∀ i j p, n ≤ i → n ≤ j → widthAt k ≤ p → ∀ {m : N M} (c : Coins m),
    ev i ≤ c.width → ev j ≤ c.width →
      stretch (lOne c (Approximation f a i p x) (Approximation f a j p y)) k ≤
        times (pow p) m

theorem smooth (v : Brackets f) (b : Rounding.Cube f)
    (e : ∀ a k, UniformRows (BandCut f a k) (Kept U j))
    (h : ∀ x, Kept U j x → ∀ a k, ∃ n, BandCut f a k n x) :
    Smooth f (Kept U j) := by
  intro a k
  have r : ChoiceDef M (BandCut f a k) :=
    fun n h => cutD (FnV.fixed v.inside) (Num.const _) (Num.const _) n h
  have l : nested (BandCut f a k) := by
    intro i j t x w
    exact Thin.sub w fun _ p u => p (fun _ z => u _ (ll t z))
  obtain ⟨n,z⟩ := compact_cut r l (e a k) (fun x t => h x t a k)
  exact ⟨n,fun x y u w p _ _ _ i j q _ c l g => neighbor v b (z x u) (z y w) p i j q c l g⟩
end MartinLR.Recovery.Hidden
