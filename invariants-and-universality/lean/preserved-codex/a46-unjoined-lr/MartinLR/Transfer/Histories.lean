import MartinLR.Transfer.Block

/-! Finite conditioning over the actual internal space of outcomes.
The history may encode previous copies, earlier ranks and report data. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Rounding
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

open Counting
namespace Trials
variable {h f g : Fn M} {m n j i d t : N M} {P : N M → Prop}

def onlyAt (j x i : N M) := if j = i then x else 0
theorem only_in (j x : N M) : Inside (onlyAt j x) :=
  graph_exists (Num.cond ((Num.const _).eq (Num.norm (V.root M))) (Num.const _) (Num.const _))
theorem single (x : N M) (l : j < n) : accum (onlyAt j x) n = x := by
  have card : tally (fun i => j = i) n = 1 :=
    (tally_card (P:=fun i => j=i) (fun i => (Num.const _).eq i) n).eq
      (Card.one (a:=j) (fun _ => ⟨fun b => b.1.symm,by rintro rfl; exact ⟨rfl,l⟩⟩))
  have e : accum (onlyAt j 1) n = 1 :=
    (RR.Internal.Listing.Lottery.Shift.Energy.tally_eq (fun i => j=i) n).trans card
  have w : onlyAt j x = (fun i => times x (onlyAt j 1 i)) := by
    funext i
    unfold onlyAt
    split
    · exact ((times_comm x 1).trans (unit_times x)).symm
    exact (times_zero _).symm
  rw [w,RR.Internal.Energy.sum_scale (only_in _ _),e,times_comm,unit_times]

def gift (h f : Fn M) (P : N M → Prop) (k i : N M) :=
  if h i = k ∧ P i then f k else 0
theorem gift_table (u : Inside h) (v : Inside f) (p : LocalPred M P) :
    Block.Table (gift h f P) :=
  fun k i => Num.cond ((((FnV.fixed u).call i).eq k).and (p i))
    ((FnV.fixed v).call k) (Num.const _)

def reward (h f : Fn M) (P : N M → Prop) (i : N M) :=
  if P i then f (h i) else 0
theorem reward_in (u : Inside h) (v : Inside f) (p : LocalPred M P) :
    Inside (reward h f P) :=
  graph_exists (Num.cond (p (Num.norm (V.root M)))
    ((FnV.fixed v).call ((FnV.fixed u).call (Num.norm (V.root M)))) (Num.const _))

theorem paid (u : Inside h) (v : Inside f) (p : LocalPred M P)
    (b : ∀ i, i < n → h i < m) :
    accum (fun k => accum (gift h f P k) n) m = accum (reward h f P) n := by
  have q := @gift_table M h f P u v p
  rw [Block.exchange (F:=gift h f P) (gift_table u v p)]
  have e : Block.Table (fun i k => gift h f P k i) := fun i k => q k i
  apply RR.Internal.Listing.Lottery.sigma_eq (Block.Table.sums e m) (reward_in u v p)
  intro i hi
  have w : (fun k => gift h f P k i) = onlyAt (h i) (reward h f P i) := by
    funext k
    by_cases a : h i = k
    · subst k; simp only [gift,onlyAt,reward,true_and,ite_true]
    simp only [gift,onlyAt,a,false_and,ite_false]
  rw [w,single _ (b i hi)]

theorem row (u : Inside h) (_v : Inside f) (p : LocalPred M P) (n k : N M) :
    accum (gift h f P k) n = f k*tally (fun i => h i = k ∧ P i) n := by
  let B := fun i => h i = k ∧ P i
  let g := fun i => if B i then (1:N M) else 0
  have w : gift h f P k = fun i => times (f k) (g i) := by
    funext i
    unfold gift g B
    split
    · exact ((times_comm _ 1).trans (unit_times _)).symm
    exact (times_zero _).symm
  have a : LocalPred M B := fun i => (((FnV.fixed u).call i).eq (Num.const _)).and (p i)
  have z : Inside g :=
    graph_exists (Num.cond (a (Num.norm (V.root M))) (Num.const _) (Num.const _))
  have y : accum g n = tally B n := by
    rw [← RR.Internal.Listing.Lottery.Shift.Energy.tally_eq B n]
    change accum g n = accum (fun i => @ite (N M) (B i) (Classical.propDecidable _) 1 0) n
    apply congrArg (fun f => accum f n)
    funext i; by_cases h : B i <;> simp only [g,h,ite_true,ite_false]
  rw [w,RR.Internal.Energy.sum_scale z,y]
  rfl

theorem sum_scaled (u : Inside f) (x n : N M) :
    accum (fun i => x*f i) n = x*accum f n := RR.Internal.Energy.sum_scale u x n

theorem scaled_in (u : Inside f) (x : N M) : Inside (fun i => x*f i) :=
  graph_exists (timesD (Num.const _) ((FnV.fixed u).call (Num.norm (V.root M))))

theorem conditional (u : Inside h) (v : Inside f) (p : LocalPred M P)
    (chance : ∀ k, tally (fun i => h i=k) n ≤ d*tally (fun i => h i=k ∧ P i) n) :
    accum (fun i => f (h i)) n ≤ d*accum (reward h f P) n := by
  obtain ⟨m,b⟩ := finite_bound u n
  have r : LocalPred M (fun _ => True) :=
    fun _ => (D.no _).neg.congr fun _ => ⟨fun _ => trivial,fun _ x => x⟩
  have l (i) (y : i<n) := ltS.mpr (b i y)
  have w : (fun i => f (h i)) = reward h f (fun _ => True) := by
    funext i; simp only [reward,ite_true]
  rw [w,←paid u v r l,←paid u v p l,←sum_scaled (Block.Table.sums (gift_table u v p) n)]
  apply sum_sub (Block.Table.sums (gift_table u v r) _)
    (scaled_in (Block.Table.sums (gift_table u v p) _) d)
  intro k _
  rw [row u v r,row u v p]
  simp only [and_true]
  apply ll (monotone (f k) (chance k))
  exact .inl (by grind)

end Trials
end MartinLR.Transfer

