import IU1853PlanStage

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

variable {s : ℕ → ℕ}

/-- All earlier decisions still hold when the current tuple is
projected to any selected earlier frontier. -/
theorem inherited_decisions (A : ℕ → Layer ι s)
    (h : ∀ n, Layer.Next P (A n) (A (n+1)))
    (ha : StrictMono (fun n => (A n).a)) {j l : ℕ} (hjl : j ≤ l)
    (x z : ι → BinNode) (hx : ∀ i, (x i).length = (A l).a) (hz : (A l).G x z) :
    (A j).G (fun i => (x i).take (A j).a) z := by
  induction l, hjl using Nat.le_induction generalizing x with
  | base =>
    have e : (fun i => (x i).take (A j).a) = x :=
      funext fun i => List.take_of_length_le (hx i).le
    rwa [e]
  | succ l hle ih =>
    have hcut (i : ι) : ((x i).take (A l).a).length = (A l).a :=
      (List.length_take ..).trans
        (min_eq_left ((ha.monotone (Nat.le_succ l)).trans_eq (hx i).symm))
    have hstep := ih _ hcut ((h l).inheritG x z hx hz)
    have hmin : min (A j).a (A l).a = (A j).a := min_eq_left (ha.monotone hle)
    simpa only [List.take_take,hmin] using hstep

/-- The normalization (*) of p. 55 on the actual strong levels.
The last coordinate is sampled on the same selected indices, so
its entire successor frontier is retained in the pullback test. -/
theorem normalized_route [Finite ι] [Nonempty ι] (ih : OneHD ι)
    (hs : StrictMono s) (h0 : s 0 = 0) (P : (ι → BinNode) → BinNode → Prop) :
    ∃ R : Route ι s, Normalized R.a (s ∘ R.L) (fun z y => P (fun i => R.push i (z i)) y) := by
  classical
  choose next hnext using fun A : Layer ι s => A.extend ih hs P
  let A : ℕ → Layer ι s := Nat.rec (motive := fun _ => Layer ι s)
    (Layer.initial ι h0) (fun _ M => next M)
  have h (n : ℕ) : Layer.Next P (A n) (A (n+1)) := hnext (A n)
  have ha : StrictMono (fun n => (A n).a) := by
    apply strictMono_nat_of_lt_succ
    intro n
    change (A n).a < (A (n+1)).a
    rw [(h n).width]
    exact Nat.lt_add_of_pos_right (Nat.sub_pos_of_lt (hs (Nat.lt_succ_self _)))
  let R : Route ι s := ⟨fun n => (A n).a,fun n => (A n).L,fun n => (A n).f,rfl,rfl,ha,
    strictMono_nat_of_lt_succ (fun n => (h n).lt),fun n => (h n).width,
    fun n => (A n).level,fun n => (h n).child⟩
  refine ⟨R,?_⟩
  intro j y hy l hj z hz
  let x (i : ι) := (z i).take (A (j+1)).a
  have hx (i : ι) : (x i).length = (A (j+1)).a :=
    (List.length_take ..).trans (min_eq_left ((ha.monotone hj).trans_eq (hz i).symm))
  have hz' := (A l).good z hz
  have hG := inherited_decisions A h ha (show j+1 ≤ l from hj) z _ hz hz'
  have e : (fun i => R.push i (z i)) = (fun i => (A l).f i (z i)) :=
    funext fun i => R.push_eq i (hz i)
  have e' : (fun i => R.push i ((z i).take (R.a (j+1)))) = (fun i => (A (j+1)).f i (x i)) :=
    funext fun i => R.push_eq i (n := j+1) (x := x i) (hx i)
  change P (fun i => R.push i (z i)) y ↔ P (fun i => R.push i ((z i).take (R.a (j+1)))) y
  rw [e,e']
  exact (h j).current x _ hx hG y hy

#print axioms inherited_decisions
#print axioms normalized_route

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL
