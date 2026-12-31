import MartinLR.Transfer.Counting
import RR.ModelIndicator
import RR.ModelCoefficientScore

/-! Finite block scores on a common integer mesh. A value of zero is
reserved for the blank. The parameter t is e/256 in mesh units. -/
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
open RR.Internal.Listing.Lottery (tallyD)
namespace Block
variable {m n i j t : N M} {g f : Fn M}

def Table (F : N M → N M → N M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {p q : Γ → N M},
    Num A p → Num A q → Num A (fun x => F (p x) (q x))
variable {F : N M → N M → N M}

theorem Table.flip (v : Table F) : Table (fun i j => F j i) := fun i j => v j i
theorem Table.row (v : Table F) (i) : Inside (F i) :=
  graph_exists (v (Num.const _) (Num.norm (V.root M)))
theorem Table.sums (v : Table F) (n) : Inside (fun i => accum (F i) n) :=
  graph_exists (accum_param (b:=fun z => F (asN M z))
    (Num.const _) (v (Num.norm (V.root M)).up (Num.norm (V.last _))))

theorem plus_sum (p : Inside f) (q : Inside g) (n : N M) :
    accum (fun i => f i + g i) n = accum f n + accum g n :=
  RR.Internal.Listing.Lottery.sigma_add p q n

theorem exchange (v : Table F) (m n : N M) :
    accum (fun i => accum (F i) n) m =
    accum (fun j => accum (fun i => F i j) m) n := by
  apply D.ind (r:=fun k => accum (fun i => accum (F i) n) k =
    accum (fun j => accum (fun i => F i j) k) n) _ _ _ m
  · let k := Num.norm (V.root M)
    exact (accumD (v.sums n) k).eq
      (accum_param (b:=fun z j => accum (fun i => F i j) (asN M z)) (Num.const _)
        (accum_param (A:=(base M).up) (b:=fun z i => F i (asN M z.2)) k.up
          (v (Num.norm (V.last _)) (Num.norm (V.last (base M))).up)))
  · rw [accum_zero (v.sums _)]
    have z : (fun j => accum (fun i => F i j) 0) = fun _ => 0 :=
      funext fun j => accum_zero (Table.row (F:=fun i j => F j i) (Table.flip v) j)
    rw [z]
    exact ((times_comm 0 n).trans (times_zero n)).symm
  intro k h
  have z : (fun j => accum (fun i => F i j) (S k)) =
      fun j => accum (fun i => F i j) k + F k j :=
    funext fun j => accum_s (Table.row (F:=fun i j => F j i) (Table.flip v) j) k
  rw [z,accum_s (v.sums _),h,plus_sum (Table.sums (F:=fun i j => F j i) (Table.flip v) k) (v.row k)]
  rfl

theorem markov {P : N M → Prop} (p : LocalPred M P) (u : Inside f)
    (h : ∀ i, i < n → P i → t ≤ f i) :
    t * tally P n ≤ accum f n := by
  let k := fun i => if P i then (1:N M) else 0
  have d : Inside k := graph_exists (Num.cond (p (Num.norm (V.root M))) (Num.const _) (Num.const _))
  have e : accum k n = tally P n := RR.Internal.Listing.Lottery.Shift.Energy.tally_eq _ _
  rw [← e,← mul_eq,← RR.Internal.Energy.sum_scale d]
  apply sum_sub (f:=fun i => times t (k i)) (graph_exists
    (timesD (Num.const _) ((FnV.fixed d).call (Num.norm (V.root M))))) u
  intro i j
  by_cases a : P i
  · simp only [k,ite_eq_left a,times_comm t,unit_times]
    exact h _ j a
  simp only [k,ite_eq_right a,times_zero]
  exact zle _

/-- After conditioning down to the fresh block, each child score costs
at most t on average. The G-filter at e/16 is exactly sixteen times t. -/
theorem atom (v : Table F) (u : Inside g) (ht : 0 < t) (hm : 0 < m)
    (tower : ∀ j, j < m → accum (F j) n ≤ t*n)
    (word : ∀ i, i < n → g i = S j →
      16*t*m < accum (fun l => F l i) m) :
    16 * tally (fun i => g i = S j) n ≤ n := by
  have d : LocalPred M (fun i => g i = S j) :=
    fun i => ((FnV.fixed u).call i).eq (Num.const _)
  have q := markov (P:=fun i => g i = S j) d (Table.sums (F:=fun i j => F j i) (Table.flip v) m)
    (fun i l h => le_of_lt (word i l h))
  rw [← exchange v] at q
  have b : accum (fun l => accum (F l) n) m ≤ t*n*m :=
    sum_sub (v.sums n) (const_in _) tower
  apply cancel_pos (t:=t*m) (RR.Internal.Energy.positive_times ht hm)
  rw [show t*m*(16*tally (fun i => g i = S j) n)=16*t*m*tally (fun i => g i = S j) n by grind,
    show t*m*n=t*n*m by grind]
  exact ll q b

def ordinary (g : Fn M) (i : N M) := 0 < g i
def portion (g : Fn M) (k i : N M) := ordinary g i ∧ g i ≤ k
def weight (g : Fn M) (n k : N M) := tally (portion g k) n

theorem ordinaryD (p : Inside g) : LocalPred M (ordinary g) :=
  fun i => (Num.const _).lt ((FnV.fixed p).call i)
theorem portionD (p : Inside g) (k) : LocalPred M (portion g k) :=
  fun i => (ordinaryD p i).and (((FnV.fixed p).call i).le (Num.const k))
theorem weightD {J : Γ → N M} (p : Inside g) (n) (k : Num A J) :
    Num A (fun z => weight g n (J z)) :=
  tallyD (P:=fun z => portion g (J z))
    ((ordinaryD p (Num.norm (V.last _))).and
      (((FnV.fixed p).call (Num.norm (V.last _))).le k.up)) (Num.const _)

theorem weight_zero (p : Inside g) (n) : weight g n 0 = 0 :=
  (tally_card (portionD p 0) n).eq (Card.zero (fun _ h => nlt h.1.2 h.1.1))

theorem increment (p : Inside g) (n k) :
    weight g n (S k) = weight g n k + tally (fun i => g i = S k) n := by
  have q : LocalPred M (fun i => g i = S k) :=
    fun i => ((FnV.fixed p).call i).eq (Num.const _)
  apply (tally_card (portionD p (S k)) n).eq
  apply (tally_card (portionD p k) n).add (tally_card q n)
  · rintro i ⟨⟨_,e⟩,_⟩ ⟨b,_⟩
    rw [b] at e
    exact nlt e (next _)
  intro i
  constructor
  · rintro ⟨⟨b,u⟩,h⟩
    rcases u with e|e
    · exact .inr ⟨e,h⟩
    exact .inl ⟨⟨b,ltS.mp e⟩,h⟩
  rintro (⟨⟨b,u⟩,h⟩|⟨e,h⟩)
  · exact ⟨⟨b,.inr (ltS.mpr u)⟩,h⟩
  exact ⟨⟨by unfold ordinary; rw [e]; exact ltS.mpr (zle _),.inl e⟩,h⟩

/-- First crossing among ordinary values. Outputs with few ordinary
values are copied and need no threshold. -/
theorem crossing (p : Inside g) (u : 0 < n)
    (atoms : ∀ j, 16*tally (fun i => g i = S j) n ≤ n)
    (mass : n ≤ 2*tally (ordinary g) n) :
    ∃ k, n ≤ 4*weight g n k ∧ 2*weight g n k ≤ n := by
  let P := fun k => n ≤ 4*weight g n k
  have d : LocalPred M P := fun k =>
    (Num.const _).le (timesD (Num.const _) (weightD p n k))
  obtain ⟨v,b⟩ := finite_bound p n
  have eq : tally (ordinary g) n = weight g n v := by
    have h : (fun i => ordinary g i ∧ i<n) = (fun i => portion g v i ∧ i<n) :=
      funext fun i => propext ⟨fun f => ⟨⟨f.1,b i f.2⟩,f.2⟩,fun f => ⟨f.1.1,f.2⟩⟩
    have e := tally_card (ordinaryD p) n
    rw [h] at e
    exact e.eq (tally_card (portionD p v) n)
  rw [eq] at mass
  have two (x : N M) : 2*x = x+x := by grind
  have four (x : N M) : 4*x = x+x+(x+x) := by grind
  have z : P v := by
    unfold P
    rw [two] at mass
    rw [four]; exact ll mass (leP _ _)
  obtain ⟨k,a,l⟩ := Machine.least (P:=P) (d (Num.norm (V.root M))) ⟨v,z⟩
  refine ⟨k,a,?_⟩
  rcases casesN k with rfl|⟨j,rfl⟩
  · unfold P at a; rw [weight_zero p] at a
    exact (nlt (show n ≤ 0 by simpa only [← mul_eq,times_zero] using a) u).elim
  have h := (total n (4*weight g n j)).resolve_left (l j (next _))
  have b := atoms j
  have c (x : N M) : 16*x = 4*x+4*x+(4*x+4*x) := by grind
  rw [c,four] at b
  rw [four] at h
  rw [increment p,two]
  have w := zle (tally (fun i => g i = S j) n)
  grind

end Block
end MartinLR.Transfer

