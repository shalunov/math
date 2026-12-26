import HeadLists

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
variable {S : Setoid (R M)} {hS : Internal Z S}

abbrev Games (Z : TransitiveZF M) := maps (naturals Z) (naturals Z)
abbrev Moves (Z : TransitiveZF M) := MapM (naturals Z) (naturals Z)

/-- The first component specifies a positive length. The second
contains the bits of the block and the additional answer on odd turns. -/
def len (p : ℕ → ℕ) (n : ℕ) := (p n).unpair.1 + 1
def startAt (p : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 0 (fun n l => l + len p n)
def readBit (p : ℕ → ℕ) (k : ℕ) :=
  ∃ n j : ℕ, startAt p n + j = k ∧ j < len p n ∧
    (p n).unpair.2.unpair.1.testBit j = true

theorem start_strict (p : ℕ → ℕ) : StrictMono (startAt p) :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem in_block (p : ℕ → ℕ) (n j : ℕ) (h : j < len p n) :
    readBit p (startAt p n + j) ↔ (p n).unpair.2.unpair.1.testBit j = true := by
  constructor
  · rintro ⟨m,k,e,hk,b⟩
    have ne (i l u v : ℕ) (le : i < l) (hu : u < len p i) :
        startAt p i + u ≠ startAt p l + v :=
      ne_of_lt (lt_of_lt_of_le (Nat.add_lt_add_left hu _)
        (le_trans (show startAt p (i+1) ≤ startAt p l from
          (start_strict p).monotone le) (Nat.le_add_right _ _)))
    rcases lt_trichotomy m n with lt|rfl|gt
    · exact (ne _ _ _ _ lt hk e).elim
    · obtain rfl := Nat.add_left_cancel e
      exact b
    · exact (ne _ _ _ _ gt h e.symm).elim
  · exact fun b => ⟨n,j,rfl,h,b⟩

theorem codeMove {p : α → Moves Z} (hp : V T (fun t => (Games Z).c (p t))) (hx : Num T x) :
    Num T (fun t => p t (x t)) :=
  evalM (A:=naturals Z) (B:=naturals Z) (f:=p) (x:=x) hp hx.v

theorem codeStart {p : α → Moves Z} (hp : V T (fun t => (Games Z).c (p t))) (hx : Num T x) :
    Num T (fun t => startAt (p t).fn (x t)) := by
  have hn := (Num.last T).up (N Z)
  have hm := codeMove (p:=fun a : (α × ℕ) × ℕ => p a.1.1)
    ((hp.up (N Z)).up (N Z)) hn
  exact Num.iter (s:=fun t n l => l + len (p t).fn n) hx (Num.const 0)
    ((Num.last _).add hm.left.succ)

theorem codeBit {p : α → Moves Z} (hp : V T (fun t => (Games Z).c (p t))) (hx : Num T x) :
    D T (fun t => readBit (p t).fn (x t)) := by
  let P := T.prod (N Z)
  have idx := (Num.last T).up (N Z)
  have j := Num.last P
  have h := (hp.up (N Z)).up (N Z)
  have b := codeMove (p:=fun a : (α × ℕ) × ℕ => p a.1.1) h idx
  have d := codeStart (p:=fun a : (α × ℕ) × ℕ => p a.1.1) h idx
  exact D.some (N Z) (D.some (N Z) (((d.add j).eq ((hx.up _).up _)).and
    ((j.lt b.left.succ).and (testCode b.right.left j))))

def input (e : Numbering A) (p : ℕ → ℕ) (i : I) (j : ℕ) : Bool :=
  decide (readBit p (Nat.pair (e.num i) j))

def answer (p : ℕ → ℕ) (i j : ℕ) : Bool :=
  (p (2 * Nat.pair i j + 1)).unpair.2.unpair.2.testBit 0

theorem inputGraph (e : Numbering A) :
    ∃ r : Moves Z → Samples A, V (Games Z).toBox (fun p => (maps A (reals Z)).c (r p)) ∧
      ∀ p, arr (r p) = input e p.fn := by
  let G := (Games Z).toBox
  apply makeSamples (T:=G)
  have i := (e.code.comp (f:=Prod.snd) (V.snd G A.toBox)).up (N Z)
  have j := Num.last (G.prod A.toBox)
  have h := (V.fst G A.toBox).up (N Z)
  exact (codeBit (p:=fun t : (Moves Z × I) × ℕ => t.1.1) h (i.pair j)).congr
    fun _ => decide_eq_true_iff.symm

theorem answerGraph (Z : TransitiveZF M) :
    ∃ r : Moves Z → Listing Z,
      V (Games Z).toBox (fun p => (maps (naturals Z) (reals Z)).c (r p)) ∧
      ∀ p, arr (r p) = answer p.fn := by
  let G := (Games Z).toBox
  apply makeSamples (T:=G)
  have i := (Num.last G).up (N Z)
  have j := Num.last (G.prod (N Z))
  have h := (V.fst G (N Z)).up (N Z)
  have v := codeMove (p:=fun t : (Moves Z × ℕ) × ℕ => t.1.1) h
    ((Num.const 2).mul (i.pair j)).succ
  exact testCode v.right.right (Num.const 0)

/-- The response must cover the full output class, in both directions. -/
def Success (e : Numbering A) (a : Samples A) (f : Output A hS) (p : ℕ → ℕ) :=
  ∃ r : Samples A, ∃ u : Listing Z,
    arr r = input e p ∧ arr u = answer p ∧ listsFor a f r u

theorem arr_inj : Injective (arr (A:=A)) :=
  fun _ _ h => map_ext fun i => Subtype.ext (congrFun h i)

theorem move_inj : Injective seqCode := by
  intro p q h
  funext i
  exact (at_seq (p:=q) (i:=i) (j:=p i)).mp (h ▸ (at_seq (p:=p)).mpr rfl) |>.symm

def game (e : Numbering A) (a : Samples A) (f : Output A hS) :=
  ZFSet.range fun p : {z : Moves Z // ¬ Success e a f z.fn} => seqCode p.val.fn

theorem game_code (e : Numbering A) (a : Samples A) (f : Output A hS) :
    game e a f ∈ M := by
  obtain ⟨r,hr,er⟩ := inputGraph e
  obtain ⟨u,hu,eu⟩ := answerGraph Z
  have p := (listRelation a f).comp (r:=fun z => (r z,u z)) (hr.pairing hu)
  have d : D (Games Z).toBox (fun z => Success e a f z.fn) := by
    apply p.congr
    intro z
    constructor
    · exact fun h => ⟨r z,u z,er z,eu z,h⟩
    · rintro ⟨x,y,hx,hy,h⟩
      rw [arr_inj (hx.trans (er z).symm),arr_inj (hy.trans (eu z).symm)] at h
      exact h
  obtain ⟨b,hb,h⟩ := d.not.restrict
  have eq : game e a f = b := by
    apply ZFSet.ext
    intro t
    rw [game,ZFSet.mem_range,h]
    rfl
  rw [eq]
  exact hb

theorem game_spec (e : Numbering A) (a : Samples A) (f : Output A hS)
    (p : ℕ → ℕ) (hp : seqCode p ∈ M) :
    seqCode p ∈ game e a f ↔ ¬ Success e a f p := by
  rw [game,ZFSet.mem_range]
  constructor
  · rintro ⟨⟨q,hq⟩,he⟩
    exact move_inj he ▸ hq
  · exact fun hn => ⟨⟨⟨p,(graph_iff (A:=naturals Z) (B:=naturals Z) p).mp hp⟩,hn⟩,rfl⟩

/-- Determinacy here quantifies only over payoff codes, strategies and plays in M. -/
theorem selectionGame (ad : AD M) (e : Numbering A) (a : Samples A)
    (f : Output A hS) : Wins M (game e a f) 0 ∨ Wins M (game e a f) 1 := by
  apply ad _ (game_code e a f)
  intro t ht
  obtain ⟨p,rfl⟩ := ZFSet.mem_range.mp ht
  exact ⟨p.val.fn,rfl⟩

end InternalRHead
