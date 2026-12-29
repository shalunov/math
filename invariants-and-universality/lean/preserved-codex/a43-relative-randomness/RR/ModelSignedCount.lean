import RR.ModelCleanGrid
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Joint
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}
variable {B R T : Real M} {q p : Op M} {f : Fn M} {n d m k t a b C : N M}

/-- The unscaled counts of agreeing and disagreeing pairs. The output
word w supplies the independent bit, not any additional oracle input. -/
def matchBit (R T : Real M) (p : Op M) (f : Fn M) (m i w : N M) :=
  bit (sample w) m = bit (clean p R T (sample (f i))) m

def opposite (B R T : Real M) (q p : Op M) (f : Fn M) (k n m i w : N M) :=
  cell B R T q p f k n m i w ∧ ¬matchBit R T p f m i w

theorem cell_next (u : m < n) (B R T : Real M) (q p : Op M) (f : Fn M) (k i w : N M) :
    cell B R T q p f k n (S m) i w ↔
      cell B R T q p f k n m i w ∧ matchBit R T p f m i w := by
  constructor
  · rintro ⟨y,rfl,h,g⟩
    exact ⟨⟨y,rfl,h.mono (.inr (next _)),g⟩,((agreeCyl (sample_mem (Cyl y n))) _ u).symm.trans
      (h _ (next _)).symm⟩
  rintro ⟨⟨y,rfl,h,g⟩,e⟩
  refine ⟨y,rfl,fun j l => ?_,g⟩
  rcases ltS.mp l with rfl|v
  · exact e.symm.trans ((agreeCyl (sample_mem (Cyl y n))) _ u).symm
  exact h _ v

theorem bit_def (R T : Real M) (p : Op M) (h : Inside f) (m : N M) :
    SeqDef M (matchBit R T p f m) := by
  intro Γ A i w a b
  exact (bitD (sampleD b) (Num.const m)).eq
    (bitD (cleanD p R T (sampleD ((FnV.fixed h).call a))) (Num.const _))

theorem opposite_def (B R T : Real M) (q p : Op M) (h : Inside f) (k n m : N M) :
    SeqDef M (opposite B R T q p f k n m) :=
  fun a b => (cell_def B R T q p h k n m a b).and ((bit_def R T p h m a b).neg)

theorem split_count (u : m < n) (B R T : Real M) (q p : Op M) (h : Inside f) (k d : N M) :
    count (Pairs (cell B R T q p f k n m) d) =
      plus (count (Pairs (cell B R T q p f k n (S m)) d))
        (count (Pairs (opposite B R T q p f k n m) d)) := by
  apply Card.value
  apply (counted (SeqDef.row (pairsD (Rounding.cell_def B R T q p h k n (S m))) d)
    (pairs_bound (Rounding.cell_level _ _ _ _ _ _ _ _ _) _)).add
    (counted (SeqDef.row (pairsD (opposite_def B R T q p h k n m)) d)
      (pairs_bound (n:=n) (fun i w y => Rounding.cell_level _ _ _ _ _ _ _ _ _ i w y.1) _))
  · rintro _ ⟨i,w,rfl,_,a⟩ ⟨j,z,e,_,_,b⟩
    obtain ⟨rfl,rfl⟩ := cp_inj e
    exact b ((cell_next u _ _ _ _ _ _ _ _ _).mp a).2
  intro z
  constructor
  · rintro ⟨i,w,rfl,l,y⟩
    by_cases g : matchBit R T p f m i w
    · exact .inl ⟨i,w,rfl,l,(cell_next u _ _ _ _ _ _ _ _ _).mpr ⟨y,g⟩⟩
    exact .inr ⟨i,w,rfl,l,y,g⟩
  rintro (⟨i,w,rfl,l,y⟩|⟨i,w,rfl,l,y,_⟩)
  · exact ⟨i,w,rfl,l,((cell_next u _ _ _ _ _ _ _ _ _).mp y).1⟩
  exact ⟨i,w,rfl,l,y⟩

def Discrepancy (B R T : Real M) (q p : Op M) (f : Fn M) (k n d m : N M) :=
  let a := count (Pairs (cell B R T q p f k n (S m)) (pow d))
  let b := count (Pairs (opposite B R T q p f k n m) (pow d))
  plus (stretch b (plus m (S m))) (pow (plus d n)) < stretch a (plus m (S m))

/-- Integer form of the one-bit increment identity, with the same
denominator on both sides. Strict excess is equivalent to a signed
correlation exceeding the available geometric allowance. -/
theorem increment_iff (u : m < n) (B R T : Real M) (q p : Op M) (h : Inside f) (k d : N M) :
    let F := mean B R T q p f k n d
    plus (stretch (F m) (S m)) (pow (plus d n)) < stretch (F (S m)) (S m) ↔
      Discrepancy B R T q p f k n d m := by
  dsimp only [mean,Discrepancy]
  rw [split_count u _ _ _ _ _ h,stretch_add,stretch_s (count _),stretch_add,stretch_add,
    add_assoc,stretch_assoc,stretch_assoc]
  exact ⟨fun e => (split_lt _ _).resolve_right (fun y => nlt (monoR _ y) e),strictR _⟩

theorem persistent_discrepancy (z : Persistent B R T q p k n) (v a : N M) (h : Inside f)
    (l : Lists (Level (plus n a)) (pow (plus n a)) f) :
    ∃ m, k ≤ m ∧ m < n ∧ Discrepancy B R T q p f (ev k) (plus n v) (plus n a) m := by
  obtain ⟨m,b,c,y⟩ := z v a f h l
  exact ⟨m,b,c,(increment_iff (tll c (leP _ _)) _ _ _ _ _ h _ _).mp y⟩

end RR.Internal.Rounding
