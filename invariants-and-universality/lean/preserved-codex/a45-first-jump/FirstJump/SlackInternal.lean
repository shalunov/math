import FirstJump.MassInternal

/-!
Exact arithmetic for positive observations in the model.
The dyadic comparison accounts for the two error terms and the finite
approximation. The final comparison keeps the paper's slack of 1/10.
-/
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.MassInternal (Above)
noncomputable section
namespace FirstJump.SlackInternal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

/-- Numerals obtained by iterating the model successor. -/
private def num (M : Model.{u}) : Nat → N M
  | 0 => 0
  | n+1 => S (num M n)

private theorem num_plus (a b : Nat) :
    plus (num M a) (num M b) = num M (a + b) := by
  induction b with
  | zero => exact p0 _
  | succ n ih => rw [num,ps,ih,Nat.add_succ,num]

private theorem num_stretch (a b : Nat) :
    stretch (num M a) (num M b) = num M (a * 2 ^ b) := by
  induction b with
  | zero => rw [num,stretch_zero,Nat.pow_zero,Nat.mul_one]
  | succ n ih => rw [num,stretch_s,ih,num_plus,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]

private theorem num_le {a b : Nat} (h : a ≤ b) : num M a ≤ num M b := by
  obtain ⟨k,rfl⟩ := Nat.le.dest h
  rw [← num_plus]
  exact leP _ _

def two : N M := S (S 0)
def w : N M := S two
def b : N M := S w
def m : N M := num M 15
def costDepth : N M := plus (S (S b)) w
def cost : N M := plus 1 (plus (pow w) 1)

def ten (n : N M) := plus (stretch n w) (stretch n 1)

/-- The inequality m/2ᵈ + 1/10 ≤ r/2ᵉ, with exact internal products. -/
def Gap (m d r e : N M) :=
  plus (ten (stretch m e)) (pow (plus d e)) ≤ ten (stretch r d)

private theorem num_pow (a : Nat) : pow (num M a) = num M (2 ^ a) := by
  change stretch (num M 1) _ = _
  rw [num_stretch,Nat.one_mul]

private theorem num_ten (a : Nat) : ten (num M a) = num M (a * 10) := by
  change plus (stretch (num M a) (num M 3)) (stretch (num M a) (num M 1)) = _
  rw [num_stretch,num_stretch,num_plus,← Nat.left_distrib]

theorem pow_b : pow b = S (m (M:=M)) := by
  change pow (num M 4) = _
  rw [num_pow]
  rfl

private theorem cost_num : cost = num M 10 := by
  change plus (num M 1) (plus (pow (num M 3)) (num M 1)) = _
  rw [num_pow,num_plus,num_plus]

private theorem depth_num : costDepth = num M 9 := by
  change plus (num M 6) (num M 3) = _
  rw [num_plus]

/-- Ten times the total numerator is at most 2⁹. -/
theorem cost_le_tenth : ten cost ≤ pow (costDepth (M:=M)) := by
  rw [cost_num,depth_num,num_ten,num_pow]
  exact num_le (by decide)

/-- The stronger error estimate 10/512 ≤ 2/100. -/
theorem cost_le_fiftieth :
    plus (stretch cost (S b)) (plus (stretch cost b) (stretch cost 1)) ≤
      pow (costDepth (M:=M)) := by
  rw [cost_num,depth_num,num_pow]
  change plus (stretch (num M 10) (num M 5))
    (plus (stretch (num M 10) (num M 4)) (stretch (num M 10) (num M 1))) ≤ _
  rw [num_stretch,num_stretch,num_stretch,num_plus,num_plus]
  exact num_le (by decide)

/-- The distinguishing quarter at a wrong singleton candidate is
separated from 15/16 even after adding 1/10. -/
theorem gap_quarter : Gap 1 two (m (M:=M)) b := by
  change Gap (num M 1) (num M 2) (num M 15) (num M 4)
  rw [Gap,num_stretch,num_stretch,num_plus,num_pow,num_ten,num_ten,num_plus]
  exact num_le (by decide)

variable {a h r e j : N M} {E : Real M} {scale : Fn M}

theorem ten_add (a c : N M) : ten (plus a c) = plus (ten a) (ten c) := by
  rw [ten,stretch_add,stretch_add,add_swap]; rfl

theorem ten_stretch (a c : N M) : ten (stretch a c) = stretch (ten a) c := by
  rw [ten,stretch_swap a c w,stretch_swap a c 1,ten,stretch_add]

theorem ten_strict (l : a < r) : ten a < ten r :=
  llt (monoL _ (stretch_mono _ (le_of_lt l))) (strictR _ (stretch_lt _ l))

theorem cancel_ten (l : ten a ≤ ten r) : a ≤ r :=
  (total a r).resolve_right (fun v => nlt l (ten_strict v))

/-- The exact 1/10 gap pays the model's dyadic error term.
This works at arbitrary internal numerators and depths. -/
theorem cost_le_of_gap (g : Gap a h r e) :
    stretch (plus (stretch a costDepth) (stretch cost h)) e ≤
      stretch r (plus h costDepth) := by
  apply cancel_ten
  rw [stretch_add,stretch_swap a,← stretch_assoc cost,ten_add,ten_stretch (stretch a e),
    ten_stretch cost,stretch_assoc r,ten_stretch (stretch r h)]
  have p := stretch_mono costDepth g
  rw [stretch_add] at p
  exact ll (sum_mono (refl _) (ll (stretch_mono _ cost_le_tenth) (.inl (scaled_pow _ _)))) p

theorem quarter_cost_le :
    stretch (plus (stretch 1 costDepth) (stretch cost two)) b ≤
      stretch (m (M:=M)) (plus two costDepth) :=
  cost_le_of_gap gap_quarter

local instance : Std.Associative (@plus M) := ⟨add_assoc⟩
local instance : Std.Commutative (@plus M) := ⟨comm⟩

/-- Rescaling preserves strict comparison at the very same stage. -/
theorem above_mono (d : stretch a e ≤ stretch r h) (o : Above E scale j r e) :
    Above E scale j a h := by
  obtain ⟨n,v⟩ := o
  have s := stretch_mono n d
  rw [stretch_swap a,stretch_swap r] at s
  have t := llt s (stretch_lt h v)
  rw [← stretch_assoc (charge E j n),
    show plus (plus e (scale j)) h = plus (plus h (scale j)) e by ac_rfl,
    stretch_assoc (charge E j n)] at t
  exact ⟨n,(split_lt _ _).resolve_right (fun l => nlt (stretch_mono e l) t)⟩

theorem above_of_gap (g : Gap a h r e) (o : Above E scale j r e) :
    Above E scale j (plus (stretch a costDepth) (stretch cost h)) (plus h costDepth) :=
  above_mono (cost_le_of_gap g) o

theorem above_quarter_cost (o : Above E scale j m b) :
    Above E scale j (plus (stretch 1 costDepth) (stretch cost two)) (plus two costDepth) :=
  above_of_gap gap_quarter o

end FirstJump.SlackInternal
