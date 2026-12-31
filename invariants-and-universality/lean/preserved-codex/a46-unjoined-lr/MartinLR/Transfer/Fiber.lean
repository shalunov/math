import MartinLR.Transfer.Codes

/-! Compact neighborhoods of a regular point of the graph. The
open defect certificate includes the sign prefix, a finite depth of
graph checks, and interiority of the tested output row. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 220000
set_option maxRecDepth 5000

open RR.Internal.Cubical
open RR.Internal.Consumer (splice splice_bit)
namespace Codes
open SignStream
variable {k f : Fn M} {i j n l w e : N M} {x y z r : Real M}
  {I J T : Γ → N M} {X Y : Γ → Real M}

def Interior (y : Real M) := ∃ n, 0 < rank y n ∧ S (rank y n) < pow n

theorem interiorD (x : RV A X) : D A (fun z => Interior (X z)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  exact ((Num.const _).lt (rankD x.up i)).and ((rankD x.up i).s.lt (Energy.powD i))

theorem interior_random (h : MartinLof x y) : Interior y := by
  obtain ⟨n,l⟩ := BitOrder.lower_late h
  obtain ⟨m,k⟩ := BitOrder.upper_late h
  exact ⟨plus n m,l _ (leP _ _),k _ (leQ _ _)⟩

theorem unclipped {d : N M} (g : Affine.Clip d r x y) (p : Interior y) :
    Affine.Unclipped d r x y := by
  obtain ⟨m,a,b⟩ := p
  intro n
  have l : 0 < rank y (plus m n) := by
    have e := stretch_lt n a
    rw [zero_stretch] at e
    exact tll e (rankLower _ _ _)
  have h : S (rank y (plus m n)) < pow (plus m n) := by
    rw [pow,stretch_assoc]
    exact llt (Sle.mpr (rank_grow _ (next _) _)) (stretch_lt _ b)
  exact Affine.smaller (leQ m n) ⟨(g _).1 l,(g _).2 h⟩

def guard (k : Fn M) (r z y : Real M) (n : N M) :=
  Affine.Initial (Affine.stream k r) z y n

theorem signD (u : Inside k) (r : RV A X) (i : Num A I) :
    RV A (fun a => Affine.stream k (X a) (I a)) :=
  FnV.tape (t:=fun a l => bit (X a) (k (S (cp (I a) l))))
    (bitD r.up ((FnV.fixed u).call (i.up.cp (Num.norm (V.last _))).s))

theorem guardD (u : Inside k) (z : Real M) (r : RV A X) (y : RV A Y) (n : Num A T) :
    D A (fun a => guard k (X a) z (Y a) (T a)) := by
  apply D.allN
  apply D.allN
  let i := (Num.norm (V.last A)).up
  let j := Num.norm (V.last A.up)
  let a := rankD (laneD i (RV.const z)) j
  let b := rankD (laneD i y.up.up) j
  let d := Energy.powD i.s.s
  let w := rankD (signD u r.up.up i) j
  exact ((i.cp j).lt n.up.up).imp
      ((((Num.const _).lt b).imp (((RR.Internal.Rounding.timesD d b).add w).le
        (RR.Internal.Rounding.timesD (d.add (Num.const _)) (a.add (Num.const _))))).and
        ((b.s.lt (Energy.powD j)).imp ((RR.Internal.Rounding.timesD (d.add (Num.const _)) a).le
        (((RR.Internal.Rounding.timesD d (b.add (Num.const _))).add w).add (Num.const _)))))

theorem guard_local (u : Inside k) (h : Increasing k)
    (a : Agree x r (k (S n))) (v : guard k x z y n) : guard k r z y n := by
  intro i j t
  have l : address k i j ≤ k (S n) := le_of_lt (h _ _ (ss.mpr t))
  unfold Affine.Holds
  rw [←rank_agree (row_agree u h l a)]
  exact v _ _ t

theorem regular (u : Inside k) (g : Affine.graph k r z y) (p : MartinLof x y) (l : N M) :
    ∃ n, ∀ t, guard k r z t n → Agree y t l := by
  let Q := fun n t => l≤n ∧ (guard k r z t n → Agree y t l)
  have a : ChoiceDef M Q := fun n t => ((Num.const _).le n).and
    ((guardD u _ (RV.const _) t n).imp (agreeD (RV.const _) t (Num.const _)))
  have b (n) : Local n (Q n) := fun x s e v =>
    ⟨v.1,fun h i w => (v.2 (Affine.initialL (Affine.stream k r) z n s x (fun i t => (e i t).symm) h) i w).trans
      (e i (tll w v.1))⟩
  have d (t) : ∃ n, Q n t := by
    by_cases h : Affine.graph k r z t
    · obtain rfl := Affine.reference h g p
      exact ⟨l,refl _,fun _ _ _ => rfl⟩
    have e : ∃ n, ¬guard k r z t n := by
      apply Classical.byContradiction
      intro no
      exact h (fun i j => (not_not.mp (fun v => no ⟨S (cp i j),v⟩) :
        guard k r z t (S (cp i j))) i j (next _))
    obtain ⟨n,v⟩ := e
    exact ⟨plus l n,leP _ _,fun h => (v (Affine.initial_le h (leQ _ _))).elim⟩
  obtain ⟨n,h⟩ := RR.Internal.bounded_stage a b
    (fun _ _ l _ v => ⟨ll v.1 l,fun h => v.2 (Affine.initial_le h l)⟩) d
  exact ⟨n,fun t => (h t).2⟩

end Codes
end MartinLR.Transfer
