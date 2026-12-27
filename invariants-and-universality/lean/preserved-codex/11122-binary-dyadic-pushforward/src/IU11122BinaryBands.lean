import IU11122BranchNull

set_option maxHeartbeats 14000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h o z μ ν : V.obj}
variable {A B C D E F K M L Q T X Y Z U H S W I J R₀ τ σ eMap : V.obj}
variable {m α β δ γ π ρ θ : V.obj} {A₀ B₀ C₀ D₀ M₀ N₀ : N V}

def edge2 (hf : BinaryRun V x f) (hi : Bool) (n : N V) :=
  if hi then digitNum hf n + 1 else digitNum hf n

def Track (V : ZFCModel.{0}) (hi rev : Bool) (a b f d n : V.obj) :=
  ∃ t v w p q, V.atPair f n t ∧ (if hi then v = V.succ t else v = t) ∧ V.atPair d n w ∧
    NatMul V.toSets a w p ∧ NatMul V.toSets v b q ∧
    (if rev then V.sub q p else V.sub p q)

theorem dTrack (V : ZFCModel.{0}) (hi rev : Bool) (a b f d n : Nat) :
    V.D (fun z => Track V hi rev (z a) (z b) (z f) (z d) (z n)) := by
  unfold Track
  cases hi <;> cases rev <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
    repeat' first | apply codeNatMul | apply D.atPair | apply D.succEq | apply D.equal |
      apply D.sub | apply D.both | apply D.some

theorem track_iff (hf : BinaryRun V x f) (hd : Dyadic V d)
    (hi rev : Bool) (a b n : N V) :
    Track V hi rev a.val b.val f d n.val ↔
    (if rev then edge2 hf hi n * b ≤ a * hd.width n else a * hd.width n ≤ edge2 hf hi n * b) := by
  have edge (v) : (if hi then v = V.succ (V.app f n.val) else v = V.app f n.val) ↔
      v = (edge2 hf hi n).val := by
    cases hi <;> simp only [edge2,Bool.false_eq_true,ite_true,ite_false,next_val] <;> rfl
  constructor
  · rintro ⟨t,v,w,p,q,et,hv,ew,hp,hq,sub⟩
    rw [← map_at hf.1 et] at hv
    obtain rfl := (edge v).mp hv
    rw [← map_at hd.map ew] at hp
    obtain rfl := (mul_iff (A := a) (B := hd.width n)).mp hp
    obtain rfl := (mul_iff (A := edge2 hf hi n) (B := b)).mp hq
    cases rev <;> exact sub
  intro k
  refine ⟨_,_,_,_,_,(hf.1.2 _ n.num).2,(edge _).mpr rfl,(hd.map.2 _ n.num).2,
    (mul_iff (A := a) (B := hd.width n)).mpr rfl,
    (mul_iff (A := edge2 hf hi n) (B := b)).mpr rfl,?_⟩
  cases rev <;> exact k

theorem track_induct (hf : BinaryRun V x f) (hd : Dyadic V d) (hi rev : Bool) (i j : N V)
    (le : i ≤ j) (step : ∀ n : N V, i ≤ n →
      if rev then edge2 hf hi (n+1) ≤ edge2 hf hi n + edge2 hf hi n
      else edge2 hf hi n + edge2 hf hi n ≤ edge2 hf hi (n+1)) :
    if rev then edge2 hf hi j * hd.width i ≤ edge2 hf hi i * hd.width j
    else edge2 hf hi i * hd.width j ≤ edge2 hf hi j * hd.width i := by
  let a := edge2 hf hi i
  let b := hd.width i
  have ind := V.induct (push i.val (push a.val (push b.val (push f (V.env d))))) (fun z =>
    ¬ V.mem (z 0) (z 1) → Track V hi rev (z 2) (z 3) (z 4) (z 5) (z 0))
    ((D.neg (D.atom V 0 1)).imp (dTrack V hi rev 2 3 4 5 0))
  have start := (track_iff hf hd hi rev a b i).mpr (by unfold a b;split <;> exact le_rfl)
  apply (track_iff hf hd hi rev a b j).mp
  refine ind ?_ ?_ _ j.num (fun h => le.not_gt (N.lt.mpr h))
  · intro no
    have eq : i = 0 := le_antisymm (le_of_not_gt (fun k => no (N.lt.mp k))) (N.nonneg _)
    exact congrArg N.val eq ▸ start
  intro n mn ih no
  let m : N V := ⟨n,mn⟩
  have bound : i ≤ m+1 := le_of_not_gt fun h => no (by rw [← show m.val = n from rfl,← next_val]; exact N.lt.mp h)
  rcases bound.eq_or_lt with eq|lt
  · have en : i.val = V.succ n := (congrArg N.val eq).trans (next_val m)
    exact en ▸ start
  have im : i ≤ m := le_of_not_gt fun h => lt.not_ge (step_le.mpr h)
  have h := (track_iff hf hd hi rev a b m).mp (ih (fun k => im.not_gt (N.lt.mpr k)))
  have st := step m im
  rw [← show m.val = n from rfl,← next_val]
  apply (track_iff hf hd hi rev a b (m+1)).mpr
  rw [hd.step,mul_add]
  cases rev <;> simp only [Bool.false_eq_true,ite_true,ite_false] at h st ⊢
  · exact (add_le_add h h).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right st (N.nonneg _))
  exact (mul_le_mul_of_nonneg_right st (N.nonneg b)).trans (by rw [add_mul]; exact add_le_add h h)

theorem nested2 (hf : BinaryRun V x f) (hd : Dyadic V d) {i j : N V} (le : i ≤ j) :
    digitNum hf i * hd.width j ≤ digitNum hf j * hd.width i ∧
    (digitNum hf j+1) * hd.width i ≤ (digitNum hf i+1) * hd.width j := by
  refine ⟨track_induct hf hd false false i j le (fun n _ => (digit_le hf n).1),
    track_induct hf hd true true i j le ?_⟩
  intro n _
  change digitNum hf (n+1)+1 ≤ digitNum hf n+1+(digitNum hf n+1)
  exact (add_le_add_left (digit_le hf n).2 1).trans (by apply le_of_eq;ring)

end
end IU11122
