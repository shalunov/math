import MartinLR.Transfer.Window

/-! Totality of the clipped graph on all inputs. This is needed
for open events with a universal quantifier over the output fiber. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting RR.Internal.Cubical
open RR.Internal.Listing.Lottery (lane laneD lane_bit)
open RR.Internal.Listing.Lottery.Shift (lane_agree)
namespace Affine
variable {n m j i d a b q w : N M} {x s y : Real M}

theorem cell_exists (v : 0<q) (d a w : N M) : ∃ b, b < q ∧ Cell d a w b q := by
  let P := fun b => (d+1)*a ≤ d*(b+1)+w+1
  have e : LocalPred M P := fun b => (Num.const _).le
    (((timesD (Num.const _) (b.add (Num.const _))).add (Num.const _)).add (Num.const _))
  by_cases p : ∃ b, b<q ∧ P b
  · obtain ⟨b,h,g⟩ := p
    obtain ⟨z,t,l⟩ := Machine.least (P:=P) (e (Num.norm (V.root M))) ⟨b,g⟩
    have u : z≤b := (total _ _).resolve_right fun k => l _ k g
    refine ⟨z,llt u h,fun f => ?_,fun _ => t⟩
    rcases casesN z with rfl|⟨k,rfl⟩
    · exact (ir _ f).elim
    have z := (total _ _).resolve_left (l k (next _))
    rw [succ_add]
    exact ll (leP _ _) (ll (le_of_lt z) (monotone _ (leP _ _)))
  rcases casesN q with rfl|⟨k,rfl⟩
  · exact (ir _ v).elim
  refine ⟨k,next _,fun _ => ?_,fun t => (ir _ t).elim⟩
  have h : d*(k+1)+w+1 < (d+1)*a :=
    (total _ _).resolve_left fun t => p ⟨k,next _,t⟩
  exact ll (monoL _ (monotone _ (leP _ _)))
    (ll (leP _ _) (ll (le_of_lt h) (monotone _ (leP _ _))))

theorem cell_smaller (e : Cell d (rank x m) (rank s m) (rank y m) (pow m))
    (u : n≤m) : Cell d (rank x n) (rank s n) (rank y n) (pow n) := by
  obtain ⟨k,rfl⟩ := apart u
  constructor
  · intro h
    have b : 0 < rank y (plus n k) := by
      have t := stretch_lt k h
      rw [zero_stretch] at t
      exact tll t (rankLower _ _ _)
    apply cancel_stretch (n:=k)
    change stretch (plus _ _) _ ≤ _
    rw [stretch_add,mul_stretch,mul_stretch]
    exact ll (sum_mono (monotone _ (rankLower _ _ _)) (rankLower _ _ _))
      (ll (e.1 b) (monotone _ (rank_high _ _ _)))
  intro h
  have b : S (rank y (plus n k)) < pow (plus n k) := by
    rw [pow,stretch_assoc]
    exact llt (Sle.mpr (rank_grow y (next _) k)) (stretch_lt _ h)
  apply cancel_stretch (n:=k)
  rw [show d*(rank y n+1)+rank s n+1=plus (d*(rank y n+1)) (rank s n+1) by
    rw [plus_eq]; grind,stretch_add,mul_stretch,mul_stretch]
  have h := e.2 b
  rw [show d*(rank y (plus n k)+1)+rank s (plus n k)+1=
    plus (d*(rank y (plus n k)+1)) (rank s (plus n k)+1) by simp only [plus_eq]; grind] at h
  exact ll (monotone _ (rankLower _ _ _)) (ll h
    (sum_mono (monotone _ (rank_high _ _ _)) (rank_high _ _ _)))

variable {W : N M → Real M}
def Holds (W : N M → Real M) (x y : Real M) (i j : N M) :=
  Cell (factor i) (rank (lane i x) j) (rank (W i) j) (rank (lane i y) j) (pow j)

theorem holdsD {I J : Γ → N M} {X Y : Γ → Real M} (f : StreamDef W)
    (x : RV A X) (y : RV A Y) (i : Num A I) (j : Num A J) :
    D A (fun z => Holds W (X z) (Y z) (I z) (J z)) := by
  let d := stretchD (Num.const (1:N M)) i.s.s
  let a := rankD (laneD i x) j
  let b := rankD (laneD i y) j
  let w := rankD (f i) j
  exact (((Num.const _).lt b).imp (((timesD d b).add w).le
    (timesD (d.add (Num.const _)) (a.add (Num.const _))))).and
    ((b.s.lt (stretchD (Num.const _) j)).imp ((timesD (d.add (Num.const _)) a).le
      (((timesD d (b.add (Num.const _))).add w).add (Num.const _))))

theorem partial_output (f : StreamDef W) (x : Real M) (n : N M) :
    ∃ y, ∀ i, i<n → Holds W x y i n := by
  apply D.ind (r:=fun j => j≤n → ∃ y, ∀ i, i<j → Holds W x y i n) _ _ _ n (refl _)
  · let j := Num.norm (V.root M)
    apply (j.le (Num.const _)).imp
    apply D.exR
    apply D.allN
    let y := (RV.view (V.last (base M))).up
    let i := Num.norm (V.last (base M).up)
    exact (i.lt j.up.up).imp (holdsD f (RV.const _) y i (Num.const _))
  · exact fun _ => ⟨x,fun i l => (lt0 _ l).elim⟩
  intro j ih h
  obtain ⟨y,p⟩ := ih (le_of_lt (Sle.mp h))
  obtain ⟨b,t,l⟩ := cell_exists (pow_pos n) (factor j) (rank (lane j x) n) (rank (W j) n)
  obtain ⟨z,v,e⟩ := replace j n (cp n n) y t
  refine ⟨z,fun i q => ?_⟩
  rcases ltS.mp q with rfl|q
  · unfold Holds; rwa [e]
  have a : Agree (lane i y) (lane i z) n := by
    intro k u
    rw [lane_bit,lane_bit]
    exact v _ (at_lane (refl _) (IU823FO.trans q (Sle.mp h)) u)
      (fun g => ne_of_lt q ((lo_cp _ _).symm.trans g.1))
  unfold Holds
  rw [←rank_agree a];exact p i q

def Initial (W : N M → Real M) (x y : Real M) (n : N M) :=
  ∀ i j, cp i j < n → Holds W x y i j

theorem initialD {I : Γ → N M} {X Y : Γ → Real M} (f : StreamDef W)
    (x : RV A X) (y : RV A Y) (n : Num A I) :
    D A (fun z => Initial W (X z) (Y z) (I z)) := by
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  exact ((i.cp j).lt n.up.up).imp (holdsD f x.up.up y.up.up i j)

theorem initialL (W : N M → Real M) (x : Real M) (n) : Local n (fun y => Initial W x y n) := by
  intro a b e h i j g
  unfold Holds
  rw [←rank_agree (lane_agree i (le_of_lt g) e)]
  exact h i j g

theorem initial_le (v : Initial W x y m) (l : n ≤ m) : Initial W x y n :=
  fun _ _ e => v _ _ (tll e l)

theorem graph_total {k : Fn M} (u : Inside k) (r x : Real M) :
    ∃ y, graph k r x y := by
  let W := stream k r
  have f : StreamDef W := streamD u r
  let E := fun n y => ¬Initial W x y n
  have d : ChoiceDef M E := fun i y => (initialD f (RV.const _) y i).neg
  apply Classical.byContradiction
  intro no
  have all (y) : ∃ n, E n y := by
    apply Classical.byContradiction
    intro b
    exact no ⟨y,fun i j => (not_not.mp (fun p => b ⟨S (cp i j),p⟩) :
      Initial W x y (S (cp i j))) i j (next _)⟩
  obtain ⟨n,q⟩ := RR.Internal.bounded_stage d (fun n => (initialL W x n).neg)
    (fun _ _ l _ v p => v (initial_le p l)) all
  obtain ⟨y,h⟩ := partial_output f x n
  exact q y (fun i j l =>
    cell_smaller (s:=W i) (x:=lane i x) (y:=lane i y)
      (h i (llt (cpL _ _) l)) (le_of_lt (llt (cpR _ _) l)))

end Affine
end MartinLR.Transfer
