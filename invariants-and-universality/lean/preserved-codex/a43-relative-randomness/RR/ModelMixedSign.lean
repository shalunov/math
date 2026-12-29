import RR.ModelGridExchange
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {F C Q : N M → N M → Prop} {h n r k a d m : N M} {f g x y u : Fn M}
variable {B R T : Real M} {p q : Op M}

def outerIndex (R T : Real M) (p : Op M) (f g : Fn M) (m i : N M) :=
  safe (focus p) R T (sample (f (lo (g i)))) m

def targetBit (g : Fn M) (m i : N M) := bit (sample (hi (g i))) m

def compareBit (R T : Real M) (p : Op M) (f g : Fn M) (m h d i z : N M) :=
  matchBit R T (focus p) f m (change f (S m) h d (lo (g i)) z) (hi (g i))

theorem outer_in (R T : Real M) (p : Op M) (a : Inside f) (b : Inside g) (m : N M) :
    Inside (outerIndex R T p f g m) := by
  let i := Num.norm (V.root M)
  exact graph_exists (safeD (focus p) R T
    (sampleD ((FnV.fixed a).call ((FnV.fixed b).call i).lo)) (Num.const m))

theorem compareD (R T : Real M) (p : Op M) (a : Inside f) (b : Inside g) (m h d : N M) :
    SeqDef M (compareBit R T p f g m h d) := by
  intro Γ A i j v w
  have t := (FnV.fixed b).call v
  exact bit_def R T (focus p) a m (changeD a _ _ _ t.lo w) t.hi

theorem compare_spec (R T : Real M) (p : Op M)
    (t : Lists (Level (S d)) (pow (S d)) f)
    (j : Lists (Outside (S d) n) (pow (plus (S d) n)) g) (e : extent (S m) h ≤ d)
    (i : N M) (a : i < pow (plus (S d) n)) (w : N M)
    (l : outerIndex R T p f g m i < h) :
    compareBit R T p f g m h (S d) i w ↔
      signAt (outerIndex R T p f g m) (targetBit g m) i w := by
  obtain ⟨k,z,o,b,_⟩ := j.has a
  simp only [outerIndex,o,lo_cp] at l
  have y := change_spec t e b w
  simp only [compareBit,matchBit,signAt,targetBit,outerIndex,o,lo_cp,hi_cp,y.2,
    (fill_choice p R T (sample (f k)) (sample w) m h).2.2 l,eq_comm]

/-- A row with no reachable selected bit contributes zero when its
approximating section is empty. The error term will pay for such rows. -/
theorem mixed_energy (c : SeqDef M C) (v : Inside u) (z : SeqDef M Q)
    (b : ∀ i, y i = 0 ∨ y i = 1) (q : ∀ i, i < n → Close u (x i) k)
    (t : ∀ i w, i < n → C i w → x i < h)
    (p : ∀ i, i < n → ∀ w, x i < h → (Q i w ↔ signAt x y i w)) :
    accum (fun i => square (amplitude C Q i)) n ≤ ballEnergy C u k h n := by
  let i := Num.norm (V.root M)
  unfold ballEnergy
  apply sum_sub
  · exact sq_in (dist_in (count_in (yesD c z)) (count_in (noD c z)))
  · apply graph_exists
    apply accum_param (Num.const h)
    exact contributionD c v k i.up (Num.norm (V.last _))
  intro a l
  by_cases e : x a < h
  · have y₀ : Q a = signAt x y a := funext fun w => propext (p a l w e)
    have eq : amplitude C Q a = coefficient C a (x a) := by
      rw [← signed_coefficient C x y a (b a)]
      unfold amplitude rowCount yes no
      rw [y₀]
    have g : Inside (contribution C u k a) := graph_exists (contributionD c v k (Num.const _) i)
    have m := one_term g e
    rw [eq]
    rwa [contribution,ite_eq_left (q a l)] at m
  have o : count (yes C Q a) = 0 :=
    (Card.zero (fun w g => e (t _ _ l g.1))).value
  have s : count (no C Q a) = 0 :=
    (Card.zero (fun w g => e (t _ _ l g.1))).value
  rw [amplitude,rowCount,rowCount,o,s,distance,cut0,p0,square,times_zero]
  exact zle _

theorem mixed_discrepancy (a : Inside f) (b : Inside g)
    (t : Lists (Level (S d)) (pow (S d)) f)
    (j : Lists (Outside (S d) n) (pow (plus (S d) n)) g) (e : extent (S m) h ≤ d)
    (l : m < n) (z : Discrepancy B R T q (focus p) f k n (S d) m) :
    let F := mixed (cell B R T q (focus p) f k n m) f g (S m) h (S d)
    let Q := compareBit R T p f g m h (S d)
    let N := pow (plus (S d) n)
    let r := plus m (S m)
    plus (stretch (gridSize (no F Q) N) r) (stretch N h) < stretch (gridSize (yes F Q) N) r := by
  have y := mixed_total (Rounding.cell_def B R T q (focus p) a k n (S m)) a b
    (Rounding.cell_level _ _ _ _ _ _ _ _ _) t j e
  have w := mixed_total (opposite_def B R T q (focus p) a k n m) a b
    (n:=n) (fun i v u => Rounding.cell_level _ _ _ _ _ _ _ _ _ _ _ u.1) t j e
  have eq : mixed (cell B R T q (focus p) f k n (S m)) f g (S m) h (S d) =
      yes (mixed (cell B R T q (focus p) f k n m) f g (S m) h (S d))
        (compareBit R T p f g m h (S d)) := by
    funext i v
    simp only [mixed,yes,cell_next l,compareBit,and_assoc]
  have eq' : mixed (opposite B R T q (focus p) f k n m) f g (S m) h (S d) =
      no (mixed (cell B R T q (focus p) f k n m) f g (S m) h (S d))
        (compareBit R T p f g m h (S d)) := by
    funext i v
    simp only [mixed,no,opposite,compareBit,and_assoc]
  dsimp only
  rw [← eq,← eq',y,w,stretch_swap,stretch_swap (gridSize (cell _ _ _ _ _ _ _ _ _) _),
    ← stretch_add]
  exact stretch_lt h z

end RR.Internal.Rounding
