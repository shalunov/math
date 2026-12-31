import LeastPredecessor.Certificate
open Set MeasureTheory Encodable
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder rawCylinder_closed)
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode rawCylinder_at)
open InvariantsUniversality.Chapter8.MissingMass (join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
namespace LeastPredecessor.Upper
noncomputable section
local notation "R" => ActualTotalRecursiveIn
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {O : Set (ℕ →. ℕ)} {A B G V S x y z : Tape} {c d e : Expr}
  {a b f g l m n i v w t h : ℕ → ℕ}

/-- Sample pieces in the fixed cylinder W = cell b w. -/
def pieces (c d e : Expr) (A G : Tape) (b w l q t : ℕ) :=
  {r | Agree w r b.testBit ∧ cert c d e A (input A G r) l q t}

def enough (c d e : Expr) (A G : Tape) (b w l q t : ℕ) :=
  9 * fairHaar.real (cell b w) < 10 * fairHaar.real (pieces c d e A G b w l q t)

variable {k b w l t j q n u r p : ℕ}

theorem pieces_reads (c d e : Expr) (A G : Tape) (b w l q t : ℕ) :
    Reads (t+w) (fun z => z ∈ pieces c d e A G b w l q t) := by
  intro y z he hu
  have he' : Agree (t+w) y z := he
  exact ⟨(he'.symm.cut (by omega)).trans hu.1,
    cert_rectangle hu.2 (Agree.refl _ _) (he'.cut (by omega))⟩

theorem pieces_meas (c d e : Expr) (A G : Tape) (b w l q t : ℕ) :
    MeasurableSet (pieces c d e A G b w l q t) :=
  tile_meas (pieces_reads _ _ _ _ _ _ _ _ _ _)

theorem pieces_grow (hu : t ≤ k) : pieces c d e A G b w l q t ⊆ pieces c d e A G b w l q k :=
  fun _ hv => ⟨hv.1,hv.2.grow hu⟩

theorem pieces_eq (hg : Agree t G y) :
    pieces c d e A G b w l q t = pieces c d e A y b w l q t := by
  ext z
  exact ⟨fun hu => ⟨hu.1,cert_rectangle hu.2 hg (Agree.refl _ _)⟩,
    fun hu => ⟨hu.1,cert_rectangle hu.2 hg.symm (Agree.refl _ _)⟩⟩

theorem enough_r (c d e : Expr) {X Y : ℕ → Tape} (ha : Digits O X) (hg : Digits O Y)
    (b w : ℕ) {l t : ℕ → ℕ} (hl : R O l) (hq : R O a) (ht : R O t) :
    Check O (fun i => enough c d e (X i) (Y i) b w (l i) (a i) (t i)) := by
  let P (i : ℕ) (z : Tape) := z ∈ pieces c d e (X i) (Y i) b w (l i) (a i) (t i)
  have h : Check O (fun p => P p.unpair.1 p.unpair.2.testBit) :=
    (agree_r (.const w) (Digits.mask .right) (Digits.mask (.const b))).and
      (cert_r c d e (ha.sub .left)
        (((ha.sub .left).weave (hg.sub .left)).weave (Digits.mask .right))
        (hl.comp .left) (hq.comp .left) (ht.comp .left))
  have hc := (tiles_r P (ht.sum (.const w)) h).2
  apply (Check.lt (product (.const 9) (twoPow (ht.sum (.const w))))
    (product (product (.const 10) hc) (twoPow (.const w)))).congr
  intro i
  unfold enough
  have eq : fairHaar.real (pieces c d e (X i) (Y i) b w (l i) (a i) (t i)) =
      ((tiles (t i + w) (P i)).card : ℝ) / 2^(t i + w) :=
    tile_value (pieces_reads _ _ _ _ _ _ _ _ _ _)
  rw [cell_mass,eq,← div_eq_mul_inv,← mul_div_assoc,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

/-- An address j enumerates a word of length u using its u low-order digits. -/
def address (j u m : ℕ) := m < 2^u ∧ 2^u + m = j+1

theorem address_unique {m v a : ℕ} (h : address j u m) (h' : address j v a) :
    u = v ∧ m = a := by
  unfold address at *
  have lt : ∀ i k : ℕ, i < k → 2^i + 2^i ≤ (2:ℕ)^k := by
    intro i k hi
    rw [← mul_two, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) hi
  have eq : u = v := by
    rcases lt_trichotomy u v with hlt|he|hlt
    · have := lt _ _ hlt
      omega
    · exact he
    · have := lt _ _ hlt
      omega
  subst v
  exact ⟨rfl,by omega⟩

theorem address_covers (G : Tape) (u : ℕ) :
    ∃ j m, address j u m ∧ Agree u G m.testBit := by
  obtain ⟨m,hm,he⟩ := bit_cover G u
  have h0 : 0 < (2:ℕ)^u := by positivity
  exact ⟨2^u + m - 1,m,⟨hm,by omega⟩,Agree.symm he⟩

def request (k m h : ℕ) := Nat.pair k (Nat.pair m (Nat.pair h 0))
def recordCode (q t g u m : ℕ) := Nat.pair q (Nat.pair t (Nat.pair g (Nat.pair u m)))
def data (p : ℕ) := p.unpair.1
def depth (p : ℕ) := p.unpair.2.unpair.1
def stem (p : ℕ) := p.unpair.2.unpair.2.unpair.1
def tauLen (p : ℕ) := p.unpair.2.unpair.2.unpair.2.unpair.1
def tauBits (p : ℕ) := p.unpair.2.unpair.2.unpair.2.unpair.2

def valid (c d e : Expr) (A : Tape) (b w n j p : ℕ) :=
  address j (tauLen p) (tauBits p) ∧
  tauLen p ≤ depth p ∧ width (data p) ≤ depth p ∧ w ≤ depth p ∧
  Agree (tauLen p) (stem p).testBit (tauBits p).testBit ∧
  Agree (width (data p)) (stem p).testBit (target (data p)).testBit ∧
  enough c d e A (stem p).testBit b w (j+n) (data p) (depth p)

theorem search_r (c d e : Expr) (ha : R O (tapeNat A)) (b w : ℕ)
    {n j : ℕ → ℕ} (hn : R O n) (hj : R O j) (hp : R O a) :
    Check O (fun i => valid c d e A b w (n i) (j i) (a i)) := by
  have hq := projL hp
  have ht := projL (projR hp)
  have hg := Digits.mask (projL (projR (projR hp)))
  have hu := projL (projR (projR (projR hp)))
  have hm := projR (projR (projR (projR hp)))
  exact ((Check.lt hm (twoPow hu)).and
    (Check.eq ((twoPow hu).sum hm) (hj.sum (.const 1)))).and
    ((Check.le hu ht).and ((Check.le (projL hq) ht).and ((Check.le (.const w) ht).and
      ((agree_r hu hg (Digits.mask hm)).and
        ((agree_r (projL hq) hg (Digits.mask (projL (projR hq)))).and
          (enough_r c d e (Digits.fixed ha) hg b w (hj.sum hn) hq ht))))))

def first (c d e : Expr) (A : Tape) (b w n j p : ℕ) :=
  valid c d e A b w n j p ∧ ∀ i < p, ¬valid c d e A b w n j i

theorem first_r (c d e : Expr) (ha : R O (tapeNat A)) (b w : ℕ)
    {n j : ℕ → ℕ} (hn : R O n) (hj : R O j) (hp : R O a) :
    Check O (fun i => first c d e A b w (n i) (j i) (a i)) := by
  unfold first
  apply Check.and (search_r c d e ha b w hn hj hp)
  apply Check.all hp
  exact (search_r c d e ha b w (hn.comp .left) (hj.comp .left) .right).not

theorem first_unique (hp : first c d e A b w n j p) (hr : first c d e A b w n j r) :
    p = r := by
  rcases lt_trichotomy p r with h|h|h
  · exact (hr.2 _ h hp.1).elim
  · exact h
  · exact (hp.2 _ h hr.1).elim

theorem first_exists (hp : valid c d e A b w n j p) : ∃ p, first c d e A b w n j p := by
  have he : ∃ p, valid c d e A b w n j p := ⟨p,hp⟩
  exact ⟨Nat.find he,Nat.find_spec he,fun _ hi => Nat.find_min he hi⟩

theorem valid_of_enough {m : ℕ} (ha : address j u m) (hu : Agree u G m.testBit)
    (hk : Agree (width q) G (target q).testBit) (he : enough c d e A G b w (j+n) q t) :
    ∃ p, valid c d e A b w n j p ∧ G ∈ cell (stem p) (depth p) := by
  let a := t+u+width q+w
  obtain ⟨g,_,hg⟩ := bit_cover G a
  have h : Agree a g.testBit G := hg
  have hv : enough c d e A g.testBit b w (j+n) q a := by
    unfold enough
    rw [pieces_eq (b:=b) (w:=w) (l:=j+n) (q:=q) (c:=c) (d:=d) (e:=e) (A:=A) h]
    exact he.trans_le (mul_le_mul_of_nonneg_left
      (measureReal_mono (pieces_grow (show t ≤ a by unfold a; omega))) (by norm_num))
  refine ⟨recordCode q a g u m,?_⟩
  simp only [recordCode,valid,data,depth,stem,tauLen,tauBits,Nat.unpair_pair]
  have hu' : u ≤ a := by unfold a; omega
  have hk' : width q ≤ a := by unfold a; omega
  exact ⟨⟨ha,hu',hk',by unfold a; omega,(h.cut hu').trans hu,(h.cut hk').trans hk,hv⟩,h.symm⟩

/-- A fixed reverse word and deadline need only succeed on more than 90% of W.
    There is no requirement that the *first* success contain G. -/
theorem success_of_mass {m : ℕ} (ha : address j u m) (hu : Agree u G m.testBit)
    (hk : Agree (width q) G (target q).testBit)
    (he : 9 * fairHaar.real (cell b w) <
      10 * fairHaar.real (⋃ t, pieces c d e A G b w (j+n) q t)) :
    ∃ p, first c d e A b w n j p := by
  have lim := increase_real (U:=pieces c d e A G b w (j+n) q) (fun _ _ le => pieces_grow le)
  obtain ⟨t,ht⟩ := (((tendsto_const_nhds (x:=(10:ℝ))).mul lim).eventually
    (lt_mem_nhds he)).exists
  obtain ⟨_,hv,_⟩ := valid_of_enough ha hu hk
    (show enough c d e A G b w (j+n) q t from ht)
  exact first_exists hv

theorem sample_certified {z : Tape} (hz : z ∈ cell b w)
    (hv : computes d (input A G z) V) (hs : computes e (input A G z) S)
    (hk : Agree (width q) G (target q).testBit)
    (hw : writes c (input A V S) (deadline q) (width q) G)
    (hm : fairHaar (hit c (join (A,V)) (width q) G) < fairTestBudget l) :
    z ∈ ⋃ t, pieces c d e A G b w l q t := by
  obtain ⟨t,hu⟩ := finite_witness hv hs hk hw hm
  exact mem_iUnion.mpr ⟨t,hz,hu t le_rfl _ _ (Agree.refl _ _) (Agree.refl _ _)⟩

/-- Committed search data and resulting union of generic cylinders. -/
def schedule (c d e : Expr) (A : Tape) (b w : ℕ) : Schedule :=
  fun n j q => ∃ p, first c d e A b w n j p ∧ data p = q

def cover (c d e : Expr) (A : Tape) (b w n : ℕ) :=
  {G | ∃ j p, first c d e A b w n j p ∧ G ∈ cell (stem p) (depth p)}

theorem schedule_unique (c d e : Expr) (A : Tape) (b w : ℕ) :
    UniqueAt (schedule c d e A b w) := by
  rintro n j _ _ ⟨p,hp,rfl⟩ ⟨r,hr,rfl⟩
  rw [first_unique hp hr]

theorem schedule_listed (c d e : Expr) (b w : ℕ) (ha : ActualTuringLe A B) :
    Listed B (schedule c d e A b w) := by
  unfold Listed schedule
  apply semi_ex
  exact semi_check ((first_r c d e ha b w (projL .left) (projL (projR .left)) .right).and
    (Check.eq (projL .right) (projR (projR .left))))

theorem cover_ce (c d e : Expr) (A : Tape) (b w : ℕ) :
    Enumerated A (cover c d e A b w) := by
  let Q (n i : ℕ) (z : Tape) := first c d e A b w n i.unpair.1 i.unpair.2 ∧
    z ∈ cell (stem i.unpair.2) (depth i.unpair.2)
  have hl (n i : ℕ) : Reads (depth i.unpair.2) (Q n i) :=
    fun _ _ he hu => ⟨hu.1,(Agree.symm he).trans hu.2⟩
  have he : Semi (tapeOracle A)
      (fun p => Q p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2.testBit) := by
    have hp : R (tapeOracle A) (fun p => p.unpair.2.unpair.1.unpair.2) := projR (projL .right)
    exact semi_check ((first_r c d e (ActualTuringLe.refl A) b w .left (projL (projL .right)) hp).and
      (agree_r (projL (projR hp)) (Digits.mask (projR .right))
        (Digits.mask (projL (projR (projR hp))))))
  have eq : cover c d e A b w = fun n => {z | ∃ i, Q n i z} := by
    funext n
    ext z
    simp only [cover,mem_ofPred_eq,Q]
    constructor
    · rintro ⟨j,q,u⟩
      exact ⟨Nat.pair j q,by simpa using u⟩
    · rintro ⟨i,hi⟩
      exact ⟨_,_,hi⟩
  rw [eq]
  exact enumerate Q _ (projL (projR .right)) hl he

theorem first_spec (hp : first c d e A b w n j p) :
    (∀ y ∈ cell (stem p) (depth p),
      y ∈ cell (tauBits p) (tauLen p) ∧
      y ∈ cell (target (data p)) (width (data p))) ∧
    enough c d e A (stem p).testBit b w (j+n) (data p) (depth p) := by
  obtain ⟨_,hu,hk,_,ht,hs,he⟩ := hp.1
  exact ⟨fun _ hy => ⟨(Agree.cut hy hu).trans ht, (Agree.cut hy hk).trans hs⟩,he⟩

end
end LeastPredecessor.Upper
