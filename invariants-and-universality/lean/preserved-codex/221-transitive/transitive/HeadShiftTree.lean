import HeadBonds

open IU823
open ZFSet (pair)
open Function
open scoped Classical
noncomputable section
namespace InternalRHead
variable {M : IU823.U} {Z : IU823.TransitiveZF M} {α β γ : Type}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (actualDegree ActualDegrees)
open IU1082 (nat)
variable {I : Type} {A : SortM Z I} {T : Box Z α} {x y : α → ℕ}
open Set MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (fairHaar)
variable {S : Setoid (R M)} {hS : Internal Z S}
open RawBudgetGame (tapePrefix rawCylinder)
open IU821Internal (Basis basicOpen opensCode wordCode openSequence)
open ClassHitTests (rawXor rawXor_add_cancel rawXor_translate_cont)
open IU821Internal (Piece Works onSet omitSet yesSet IFun IPred tiny)
open RawBudgetGame (Word)
open Filter Topology

def Freezes (p q : ℕ) :=
  p.unpair.1 < q.unpair.1 ∧ ∀ i : ℕ, i.unpair.1 < p.unpair.1 → flips p i = flips q i

def Still (d p : ℕ) := d ≤ p.unpair.1 ∧ ∀ i : ℕ, i.unpair.1 < d → flips p i = false

theorem still_next {p q d : ℕ} (h : Still d p) (e : Freezes p q) : Still d q :=
  ⟨h.1.trans e.1.le,fun i hi => (e.2 i (hi.trans_le h.1)).symm.trans (h.2 i hi)⟩

theorem flips_code (hp : Num T x) (hi : Num T y) : D T (fun a => flips (x a) (y a) = true) := by
  apply ((hi.lt hp.left).and (testCode hp.right hi)).congr
  intro a
  unfold flips
  split <;> simp_all

theorem codeFreezes (hp : Num T x) (hq : Num T y) : D T (fun a => Freezes (x a) (y a)) := by
  have i := Num.last T
  have eq := sameBool (flips_code (hp.up (N Z)) i) (flips_code (hq.up (N Z)) i)
  exact (hp.left.lt hq.left).and (D.each (N Z) ((i.left.lt (hp.left.up _)).imp eq))

theorem codeStill (d : ℕ) (hp : Num T x) : D T (fun a => Still d (x a)) := by
  have i := Num.last T
  have f := (flips_code (hp.up (N Z)) i).not.congr
    (q:=fun a => flips (x a.1) a.2 = false) fun _ => by simp
  exact ((Num.const d).le hp.left).and (D.each (N Z) ((i.left.lt (Num.const d)).imp f))

def LocallyFinite (g : Tape) := ∀ i : ℕ, ∃ l, ∀ j ≥ l, g (Nat.pair i j) = false

theorem freeze_limit {c : HistFn} (hc : Num (N Z) c)
    (h : ∀ n, Freezes (c n) (c (n+1))) :
    ∃ g : R M, LocallyFinite g.val ∧
      ∀ (n i : ℕ), i.unpair.1 < (c n).unpair.1 → g.val i = flips (c n) i := by
  let g : Tape := fun i => flips (c (i.unpair.1+1)) i
  have m : V (N Z) (fun _ => IU1082.real g) := by
    have i := Num.last (N Z)
    have r := hc.comp (f:=fun t : ℕ × ℕ => t.2.unpair.1+1) i.left.succ.v
    exact V.real (x:=fun _ => g) (flips_code r i)
  have mono : StrictMono (fun n => (c n).unpair.1) := strictMono_nat_of_lt_succ fun n => (h n).1
  have stable (a b : ℕ) (le : a ≤ b) (i : ℕ) (lt : i.unpair.1 < (c a).unpair.1) :
      flips (c a) i = flips (c b) i := by
    induction le with
    | refl => rfl
    | step w ih => exact ih.trans ((h _).2 i (lt.trans_le (mono.monotone w)))
  refine ⟨⟨g,m.memM 0⟩,?_,?_⟩
  · intro i
    obtain ⟨l,t⟩ := flips_finite (c (i+1))
    refine ⟨l,fun j hj => ?_⟩
    change g (Nat.pair i j) = _
    simp only [g,Nat.unpair_pair]
    exact t _ (hj.trans (Nat.right_le_pair _ _))
  · intro n i lt
    rcases le_total n (i.unpair.1+1) with le|le
    · exact (stable _ _ le i lt).symm
    · exact stable _ _ le i ((Nat.lt_succ_self _).trans_le (mono.id_le _))

theorem pointInClosed (Z : TransitiveZF M) (B : Basis) (hB : opensCode (fun _ => B) ∈ M) :
    OpenTape Z (basicOpen B) := by
  apply openTape_of_tests Z _ (fun k r => partOpen B k r.val)
  · have t : V ((N Z).prod (Box.real Z)) (fun a => IU1082.real a.2.val) := V.snd _ _
    have i : Num ((N Z).prod (Box.real Z)) (fun p => p.1) := V.fst _ _
    exact codePart hB t (Num.const 0) i
  · exact fun k r h x hx => (part_all _ _).mpr
      ⟨k,part_move h (fun i hi => (hx i hi).symm)⟩
  · intro x hx
    obtain ⟨k,hk⟩ := (part_all _ _).mp hx
    exact ⟨k+1,Nat.succ_pos _,fun r hr => part_move (part_mono hk (Nat.le_succ _)) hr⟩

theorem coded_outside (Z : TransitiveZF M) {P : ℕ → Tape → Prop}
    (code : D ((N Z).prod (Box.real Z)) (fun a => P a.1 a.2.val))
    (move : ∀ n x y, P n x → Agree n x y → P (n+1) y)
    (locality : ∀ n x y, P n x → Agree n x y → P n y)
    (existsGood : ∃ r : Tape, ∀ n, ¬ P n r) : ∃ r : R M, ∀ n, ¬ P n r.val := by
  let U := {r : Tape | ∃ n, P n r}
  have h : OpenTape Z U := by
    apply openTape_of_tests Z U (fun k r => P k r.val) code
    · exact fun n r hr y hy => ⟨n,locality n _ _ hr fun _ hi => (hy _ hi).symm⟩
    · rintro x ⟨n,hn⟩
      exact ⟨n+1,Nat.succ_pos _,fun r hr =>
        move n x _ hn (agree_restrict hr (Nat.le_succ _))⟩
  obtain ⟨r,hr⟩ := existsGood
  have t : r ∉ U := fun ⟨n,hn⟩ => hr n hn
  obtain ⟨x,hx,_⟩ := tapes_outside h h t t
  exact ⟨x,fun n hn => hx ⟨n,hn⟩⟩

end InternalRHead
