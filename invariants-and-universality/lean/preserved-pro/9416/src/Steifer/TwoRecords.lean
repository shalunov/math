import Native
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
open InvariantsUniversality.SmoothFiber9416 (nativeRecursiveIn_pointwise_eq)
/- §8.5.5, Git 486b7300cb54306d2348e71d16f06974ff18e928. Same-clock 33-of-64 computation. -/
open Set
open scoped Classical
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def visibleVotes (v : Fin 64→Option Bool) (b : Bool) : Finset (Fin 64) :=
  Finset.univ.filter (fun i=>v i=some b)

theorem mem_visibleVotes (v : Fin 64→Option Bool) (b : Bool) (i : Fin 64) :
    i∈visibleVotes v b ↔ v i=some b := by simp [visibleVotes]

theorem visibleVotes_incompatible (v : Fin 64→Option Bool) :
    ¬(33≤(visibleVotes v false).card ∧ 33≤(visibleVotes v true).card) := by
  have hd : Disjoint (visibleVotes v false) (visibleVotes v true) := by
    apply Finset.disjoint_left.mpr
    intro i hf ht
    have h := ((mem_visibleVotes v false i).mp hf).symm.trans ((mem_visibleVotes v true i).mp ht)
    cases h
  have h := Finset.card_le_card
    (Finset.subset_univ (visibleVotes v false ∪ visibleVotes v true))
  rw [Finset.card_union_of_disjoint hd,Finset.card_univ,Fintype.card_fin] at h
  omega

/-- A finite clock instant returns an opinion only with 33 matching
actual answers. Neither an unfinished reply nor a hypothesis about
termination counts as a vote. -/
def majorityVote (v : Fin 64→Option Bool) : Option Bool :=
  if 33≤(visibleVotes v true).card then some true
  else if 33≤(visibleVotes v false).card then some false else none

theorem majorityVote_exact (v : Fin 64→Option Bool) (b : Bool) :
    majorityVote v=some b ↔ 33≤(visibleVotes v b).card := by
  cases b with
  | true =>
    by_cases ht : 33≤(visibleVotes v true).card
    · simp [majorityVote,ht]
    · by_cases hf : 33≤(visibleVotes v false).card <;> simp [majorityVote,ht,hf]
  | false =>
    by_cases hf : 33≤(visibleVotes v false).card
    · have ht : ¬33≤(visibleVotes v true).card :=
        fun ht=>visibleVotes_incompatible v ⟨hf,ht⟩
      simp [majorityVote,ht,hf]
    · by_cases ht : 33≤(visibleVotes v true).card <;> simp [majorityVote,ht,hf]

theorem majorityVote_extends {v w : Fin 64→Option Bool}
    (h : ∀ i b,v i=some b→w i=some b) (b : Bool) :
    majorityVote v=some b→majorityVote w=some b := by
  intro hv
  apply (majorityVote_exact w b).mpr
  refine ((majorityVote_exact v b).mp hv).trans (Finset.card_le_card ?_)
  intro i hi
  exact (mem_visibleVotes w b i).mpr (h i b ((mem_visibleVotes v b i).mp hi))

noncomputable def eventualVotes (v : ℕ→Fin 64→Option Bool) (b : Bool) : Finset (Fin 64) :=
  Finset.univ.filter (fun i=>∃ F,v F i=some b)

theorem finite_dovetail_vote_exact (v : ℕ→Fin 64→Option Bool)
    (stable : ∀ {F G : ℕ},F≤G→∀ i b,v F i=some b→v G i=some b) (b : Bool) :
    (∃ F,majorityVote (v F)=some b) ↔ 33≤(eventualVotes v b).card := by
  constructor
  · rintro ⟨F,hF⟩
    refine ((majorityVote_exact _ _).mp hF).trans (Finset.card_le_card ?_)
    intro i hi
    simp only [eventualVotes,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨F,(mem_visibleVotes _ _ _).mp hi⟩
  · intro hv
    let witness (i : Fin 64) :=
      if h : ∃ F,v F i=some b then Nat.find h else 0
    let F := (eventualVotes v b).sup witness
    refine ⟨F,(majorityVote_exact _ _).mpr (hv.trans (Finset.card_le_card ?_))⟩
    intro i hi
    have he : ∃ G,v G i=some b :=
      (Finset.mem_filter.mp (show i∈Finset.univ.filter (fun i=>∃ G,v G i=some b) from hi)).2
    have hW : v (witness i) i=some b := by
      rw [show witness i=Nat.find he from dite_eq_left he]
      exact Nat.find_spec he
    exact (mem_visibleVotes _ _ _).mpr (stable (Finset.le_sup hi) i b hW)

/-- One partial bit, defined by the successes of the same executable
finite-fuel search. The chosen witness only presents its partial graph;
finite evaluation itself is majorityVote and never tests totality. -/
noncomputable def partialMajorityVote (v : ℕ→Fin 64→Option Bool) : Part Bool :=
  ⟨∃ F b,majorityVote (v F)=some b,fun h=>h.choose_spec.choose⟩

theorem partialMajorityVote_at_fuel (v : ℕ→Fin 64→Option Bool)
    (stable : ∀ {F G : ℕ},F≤G→∀ i b,v F i=some b→v G i=some b)
    (b : Bool) : b∈partialMajorityVote v ↔ ∃ F,majorityVote (v F)=some b := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h.choose,h.choose_spec.choose_spec⟩
  · rintro ⟨G,hG⟩
    have h : ∃ F a,majorityVote (v F)=some a := ⟨G,b,hG⟩
    refine ⟨h,?_⟩
    have h₁ := majorityVote_extends (stable (le_max_left h.choose G))
      h.choose_spec.choose h.choose_spec.choose_spec
    have h₂ := majorityVote_extends (stable (le_max_right h.choose G)) b hG
    exact Option.some.inj (h₁.symm.trans h₂)

theorem partialMajorityVote_exact (v : ℕ→Fin 64→Option Bool)
    (stable : ∀ {F G : ℕ},F≤G→∀ i b,v F i=some b→v G i=some b)
    (b : Bool) : b∈partialMajorityVote v ↔ 33≤(eventualVotes v b).card :=
  (partialMajorityVote_at_fuel v stable b).trans (finite_dovetail_vote_exact v stable b)

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

/-- Only actual bit values count toward a vote. Malformed numerical
answers and undefined subqueries are both ignored. -/
def binaryOracleAnswer : Option ℕ→Option Bool
  | some 0 => some false
  | some 1 => some true
  | _ => none

theorem binaryOracleAnswer_eq (r : Option ℕ) (b : Bool) :
    binaryOracleAnswer r=some b ↔ r=some b.toNat := by
  cases r with
  | none => cases b <;> simp [binaryOracleAnswer]
  | some t =>
    cases t with
    | zero => cases b <;> simp [binaryOracleAnswer]
    | succ t =>
      cases t with
      | zero => cases b <;> simp [binaryOracleAnswer]
      | succ t => cases b <;> simp [binaryOracleAnswer]

def arithmeticVoterReplies (p : Baire) (code : Fin 64→Expr)
    (n fuel : ℕ) (s : Fin 64) : Option Bool :=
  binaryOracleAnswer (evalFuel p fuel (code s) n)

theorem arithmeticVoterReplies_extends (p : Baire) (code : Fin 64→Expr) (n : ℕ)
    {F G : ℕ} (h : F≤G) (s : Fin 64) (b : Bool) :
    arithmeticVoterReplies p code n F s=some b→arithmeticVoterReplies p code n G s=some b := by
  intro hb
  apply (binaryOracleAnswer_eq _ _).mpr
  exact evalFuel_extends p h (code s) n b.toNat ((binaryOracleAnswer_eq _ _).mp hb)

noncomputable def partialArithmeticMajority (p : Baire) (code : Fin 64→Expr) (n : ℕ) : Part Bool :=
  partialMajorityVote (arithmeticVoterReplies p code n)

theorem partialArithmeticMajority_exact (p : Baire) (code : Fin 64→Expr) (n : ℕ) (b : Bool) :
    b∈partialArithmeticMajority p code n ↔
      33≤(Finset.univ.filter (fun s : Fin 64=>Evaluates p (code s) n b.toNat)).card := by
  rw [partialArithmeticMajority,partialMajorityVote_exact _
    (fun h=>arithmeticVoterReplies_extends p code n h)]
  have e : eventualVotes (arithmeticVoterReplies p code n) b=
      Finset.univ.filter (fun s : Fin 64=>Evaluates p (code s) n b.toNat) := by
    ext s
    constructor
    · intro hs
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ s,?_⟩
      obtain ⟨F,hF⟩ := (Finset.mem_filter.mp
        (show s∈Finset.univ.filter (fun i=>∃ F,arithmeticVoterReplies p code n F i=some b)
          from hs)).2
      exact ⟨F,(binaryOracleAnswer_eq _ _).mp hF⟩
    · intro hs
      obtain ⟨F,hF⟩ := (Finset.mem_filter.mp
        (show s∈Finset.univ.filter (fun i=>Evaluates p (code i) n b.toNat) from hs)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,⟨F,(binaryOracleAnswer_eq _ _).mpr hF⟩⟩
  rw [e]

/-- Clocked ordinary oracle arithmetic, now asking only for those
coordinates of a potentially partial child record which are actually
queried. In particular a child need not pass a totality test. -/
def evalFuelOnPartialOracle (p : ℕ→Option ℕ) : ℕ→Expr→ℕ→Option ℕ
  | 0,_,_ => none
  | F+1,c,i =>
    match c with
    | .zero => some 0
    | .succ => some (i+1)
    | .left => some (Nat.unpair i).1
    | .right => some (Nat.unpair i).2
    | .oracle => p i
    | .pair a b => (evalFuelOnPartialOracle p F a i).bind fun m=>
      (evalFuelOnPartialOracle p F b i).bind fun n=>some (Nat.pair m n)
    | .comp a b => (evalFuelOnPartialOracle p F b i).bind (evalFuelOnPartialOracle p F a)
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalFuelOnPartialOracle p F a x
      | n+1 => (evalFuelOnPartialOracle p F (.prim a b) (Nat.pair x n)).bind fun r=>
        evalFuelOnPartialOracle p F b (Nat.pair x (Nat.pair n r))
    | .mu a => boundedSearch (fun n=>evalFuelOnPartialOracle p F a (Nat.pair i n)) (F+1) 0

theorem evalFuelOnPartialOracle_extends {p q : ℕ→Option ℕ}
    (h : ∀ i,SuccessExtends (p i) (q i)) {F G : ℕ} (hFG : F≤G) (c : Expr) (i : ℕ) :
    SuccessExtends (evalFuelOnPartialOracle p F c i) (evalFuelOnPartialOracle q G c i) := by
  induction F generalizing G c i with
  | zero => intro a ha; contradiction
  | succ F ih =>
    cases G with
    | zero => omega
    | succ G =>
      have hL := Nat.le_of_succ_le_succ hFG
      cases c with
      | zero | succ | left | right => exact extends_refl _
      | oracle => exact h i
      | pair a b =>
        exact extends_bind (ih hL a i) (fun _=>extends_bind (ih hL b i) (fun _=>extends_refl _))
      | comp a b => exact extends_bind (ih hL b i) (fun z=>ih hL a z)
      | prim a b =>
        simp only [evalFuelOnPartialOracle]
        rcases Nat.unpair i with ⟨x,n⟩
        cases n with
        | zero => exact ih hL a x
        | succ n => exact extends_bind (ih hL (.prim a b) (Nat.pair x n)) (fun r=>ih hL b _)
      | mu a =>
        exact boundedSearch_extends (fun n=>ih hL a (Nat.pair i n)) hFG 0

theorem evalFuelOnPartialOracle_total (p : Baire) (F : ℕ) (c : Expr) (i : ℕ) :
    evalFuelOnPartialOracle (fun i=>some (p i)) F c i=evalFuel p F c i := by
  induction F generalizing c i with
  | zero => rfl
  | succ F ih =>
    cases c with
    | zero | succ | left | right | oracle => rfl
    | pair a b => simp only [evalFuelOnPartialOracle,evalFuel,ih]
    | comp a b => simp only [evalFuelOnPartialOracle,evalFuel,ih]
    | prim a b =>
      simp only [evalFuelOnPartialOracle,evalFuel]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n <;> simp only [ih]
    | mu a => simp only [evalFuelOnPartialOracle,evalFuel,ih]

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

def ClockStable {A : Type} (q : ℕ→Option A) : Prop :=
  ∀ ⦃F G⦄,F≤G→SuccessExtends (q F) (q G)

theorem clockStable_const {A : Type} (u : Option A) : ClockStable (fun _=>u) :=
  fun {_F _G} _=>extends_refl u

def ClockCovers {A : Type} (q : ℕ→Option A) (x : Option A) : Prop :=
  ∀ a,x=some a→∃ F,q F=some a

theorem ClockCovers.bind {A B : Type}
    {m : Option A} {k : A→Option B} {R : ℕ→Option A} {S : ℕ→A→Option B}
    (hR : ClockStable R) (hS : ∀ a,ClockStable (fun F=>S F a))
    (hm : ClockCovers R m) (hk : ∀ a,ClockCovers (fun F=>S F a) (k a)) :
    ClockCovers (fun F=>(R F).bind (S F)) (m.bind k) := by
  intro z hz
  cases m with
  | none => contradiction
  | some a =>
    obtain ⟨F,hF⟩:=hm a rfl
    obtain ⟨G,hG⟩:=hk a z hz
    refine ⟨max F G,?_⟩
    change (R (max F G)).bind (S (max F G))=some z
    rw [hR (le_max_left F G) a hF]
    exact hS a (le_max_right F G) z hG

theorem boundedSearch_clockCovers {q : ℕ→ℕ→Option ℕ} {p : ℕ→Option ℕ}
    (hs : ∀ i,ClockStable (fun F=>q F i)) (hc : ∀ i,ClockCovers (fun F=>q F i) (p i))
    (N i : ℕ) :
    ClockCovers (fun F=>boundedSearch (q F) N i) (boundedSearch p N i) := by
  induction N generalizing i with
  | zero => intro z hz; contradiction
  | succ N ih =>
    intro z hz
    cases hp : p i with
    | none => rw [boundedSearch,hp] at hz; contradiction
    | some a =>
      obtain ⟨F,hF⟩:=hc i a hp
      cases a with
      | zero =>
        exact ⟨F,by simpa only [boundedSearch,hF,hp] using hz⟩
      | succ a =>
        rw [boundedSearch,hp] at hz
        obtain ⟨G,hG⟩:=ih (i+1) z hz
        refine ⟨max F G,?_⟩
        change boundedSearch (q (max F G)) (N+1) i=some z
        have hQ : q (max F G) i=some (a+1) := hs i (le_max_left F G) (a+1) hF
        rw [boundedSearch,hQ]
        exact boundedSearch_extends
          (fun j=>hs j (le_max_right F G)) (le_refl N) (i+1) z hG

abbrev ClockedOracle := ℕ→ℕ→Option ℕ

def OracleClockStable (v : ClockedOracle) : Prop := ∀ i,ClockStable (fun F=>v F i)

def OracleClockCovers (v : ClockedOracle) (p : Baire) : Prop :=
  ∀ i,ClockCovers (fun F=>v F i) (some (p i))

theorem partialOracle_fixed_eval_clockStable {v : ClockedOracle} (hv : OracleClockStable v)
    (F : ℕ) (c : Expr) (i : ℕ) :
    ClockStable (fun G=>evalFuelOnPartialOracle (v G) F c i) :=
  fun {_G _H} h=>evalFuelOnPartialOracle_extends (fun j=>hv j h) (le_refl F) c i

/-- Every actual bounded evaluation on a total oracle depends on
finitely many successful demand reads. Replacing the oracle by an
increasing sequence of partial records that eventually gives each
true bit preserves all such successes at some finite clock. -/
theorem partialOracle_fixed_eval_clockCovers {v : ClockedOracle} {p : Baire}
    (hs : OracleClockStable v) (hc : OracleClockCovers v p)
    (F : ℕ) (c : Expr) (i : ℕ) :
    ClockCovers (fun G=>evalFuelOnPartialOracle (v G) F c i) (evalFuel p F c i) := by
  induction F generalizing c i with
  | zero => intro a ha; contradiction
  | succ F ih =>
    have hh := partialOracle_fixed_eval_clockStable hs F
    cases c with
    | zero | succ | left | right => exact fun _ h=>⟨0,h⟩
    | oracle => exact hc i
    | pair a b =>
      exact ClockCovers.bind (hh a i)
        (fun _=>fun {_G _H} h=>extends_bind (hh b i h) (fun _=>extends_refl _)) (ih a i)
        (fun _=>ClockCovers.bind (hh b i) (fun _=>clockStable_const _)
          (ih b i) (fun _ _ h=>⟨0,h⟩))
    | comp a b =>
      exact ClockCovers.bind (hh b i) (hh a) (ih b i) (ih a)
    | prim a b =>
      simp only [evalFuel,evalFuelOnPartialOracle]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n with
      | zero => exact ih a x
      | succ n =>
        exact ClockCovers.bind (hh (.prim a b) (Nat.pair x n))
          (fun r=>hh b (Nat.pair x (Nat.pair n r))) (ih (.prim a b) (Nat.pair x n))
          (fun r=>ih b (Nat.pair x (Nat.pair n r)))
    | mu a =>
      exact boundedSearch_clockCovers (fun j=>hh a (Nat.pair i j))
        (fun j=>ih a (Nat.pair i j)) (F+1) 0

def clockedChildRecord (c : Expr) (s : Fin 64) (v : ClockedOracle) : ClockedOracle :=
  fun F i=>evalFuelOnPartialOracle (v F) F c (Nat.pair s.val i)

theorem clockedChildRecord_stable (c : Expr) (s : Fin 64) {v : ClockedOracle}
    (hv : OracleClockStable v) : OracleClockStable (clockedChildRecord c s v) :=
  fun i {_F _G} h=>evalFuelOnPartialOracle_extends (fun j=>hv j h) h c (Nat.pair s.val i)

theorem clockedChildRecord_covers (c : Expr) (s : Fin 64) {v : ClockedOracle} {p q : Baire}
    (hs : OracleClockStable v) (hc : OracleClockCovers v p)
    (hProgram : ∀ i,Evaluates p c (Nat.pair s.val i) (q i)) :
    OracleClockCovers (clockedChildRecord c s v) q := by
  intro i z hz
  obtain ⟨F,hF⟩:=hProgram i
  obtain ⟨G,hG⟩:=partialOracle_fixed_eval_clockCovers hs hc F c (Nat.pair s.val i) _ hF
  refine ⟨max F G,?_⟩
  rw [←Option.some.inj hz]
  exact evalFuelOnPartialOracle_extends (fun j=>hs j (le_max_right F G)) (le_max_left F G)
    c (Nat.pair s.val i) (q i) hG

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem binaryOracleAnswer_extends {r s : Option ℕ} (h : SuccessExtends r s) :
    SuccessExtends (binaryOracleAnswer r) (binaryOracleAnswer s) := by
  intro b hb
  exact (binaryOracleAnswer_eq _ _).mpr (h b.toNat ((binaryOracleAnswer_eq _ _).mp hb))

/-- A single serial finite-fuel algorithm for every requested bit. The
same table expression reads the appropriate child of either record,
and its output is used as a queried partial record at the next level. -/
def twoRecordDecodeFuel (code : Expr) (F : ℕ) :
    ℕ→ClockedOracle→ClockedOracle→Option Bool
  | 0,l,r => (binaryOracleAnswer (l F 0)).bind fun a=>
      (binaryOracleAnswer (r F 0)).bind fun b=>some (Bool.xor a b)
  | n+1,l,r =>
      majorityVote (fun s=>twoRecordDecodeFuel code F n
        (clockedChildRecord code s l) (clockedChildRecord code s r))

theorem twoRecordDecodeFuel_stable (code : Expr) (n : ℕ) {l r : ClockedOracle}
    (hl : OracleClockStable l) (hr : OracleClockStable r) :
    ClockStable (fun F=>twoRecordDecodeFuel code F n l r) := by
  induction n generalizing l r with
  | zero =>
    intro F G h
    exact extends_bind (binaryOracleAnswer_extends (hl 0 h)) (fun a=>
      extends_bind (binaryOracleAnswer_extends (hr 0 h)) (fun _=>extends_refl _))
  | succ n ih =>
    intro F G h b hb
    exact majorityVote_extends (fun s=>ih (clockedChildRecord_stable code s hl)
      (clockedChildRecord_stable code s hr) h) b hb

/-- Calibration of one bit against genuine records. At every internal
node only 33 valid witnesses matter; the other 31 child computations
are not required to define a single digit. -/
noncomputable def CertifiedTwoRecordBit (code : Expr) : ℕ→Baire→Baire→Bool→Prop
  | 0,p,q,b =>
      ∃ a c : Bool,p 0=a.toNat∧q 0=c.toNat∧b=Bool.xor a c
  | n+1,p,q,b =>
      33≤(Finset.univ.filter (fun s : Fin 64=>∃ a d : Baire,
        (∀ i,Evaluates p code (Nat.pair s.val i) (a i)) ∧
        (∀ i,Evaluates q code (Nat.pair s.val i) (d i)) ∧
        CertifiedTwoRecordBit code n a d b)).card

/-- A genuine calibrated finite-depth query is decided at some finite
fuel, irrespective of the contents or divergence of unneeded children.
The two parent records may themselves initially be partly undefined. -/
theorem twoRecordDecodeFuel_of_certificate (code : Expr) (n : ℕ) {l r : ClockedOracle}
    {p q : Baire} {b : Bool} (hl : OracleClockStable l) (hr : OracleClockStable r)
    (hpl : OracleClockCovers l p) (hqr : OracleClockCovers r q)
    (hcert : CertifiedTwoRecordBit code n p q b) :
    ∃ F,twoRecordDecodeFuel code F n l r=some b := by
  induction n generalizing l r p q b with
  | zero =>
    obtain ⟨a,d,ha,hd,hb⟩:=hcert
    obtain ⟨F,hF⟩:=hpl 0 a.toNat (congrArg some ha)
    obtain ⟨G,hG⟩:=hqr 0 d.toNat (congrArg some hd)
    refine ⟨max F G,?_⟩
    rw [twoRecordDecodeFuel,
      (binaryOracleAnswer_eq _ _).mpr (hl 0 (le_max_left F G) _ hF),
      show (some a).bind (fun a=> (binaryOracleAnswer (r (max F G) 0)).bind
        fun d=>some (Bool.xor a d)) =
        (binaryOracleAnswer (r (max F G) 0)).bind (fun d=>some (Bool.xor a d)) from rfl,
      (binaryOracleAnswer_eq _ _).mpr (hr 0 (le_max_right F G) _ hG)]
    exact congrArg some hb.symm
  | succ n ih =>
    let active : Fin 64→Prop := fun s=>∃ a d : Baire,
      (∀ i,Evaluates p code (Nat.pair s.val i) (a i)) ∧
      (∀ i,Evaluates q code (Nat.pair s.val i) (d i)) ∧ CertifiedTwoRecordBit code n a d b
    let marked := Finset.univ.filter active
    have hMarks : 33≤marked.card := hcert
    let V (F : ℕ) (s : Fin 64) := twoRecordDecodeFuel code F n
      (clockedChildRecord code s l) (clockedChildRecord code s r)
    have hInc : marked⊆eventualVotes V b := by
      intro s hs
      obtain ⟨a,d,ha,hd,hb⟩ := (Finset.mem_filter.mp (show s∈Finset.univ.filter active from hs)).2
      have h := ih (clockedChildRecord_stable code s hl) (clockedChildRecord_stable code s hr)
        (clockedChildRecord_covers code s hl hpl ha) (clockedChildRecord_covers code s hr hqr hd) hb
      change s∈Finset.univ.filter (fun i=>∃ F,V F i=some b)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ s,h⟩
    have hV {F G : ℕ} (h : F≤G) (s : Fin 64) :
        SuccessExtends (V F s) (V G s) :=
      twoRecordDecodeFuel_stable code n (clockedChildRecord_stable code s hl)
        (clockedChildRecord_stable code s hr) h
    exact (finite_dovetail_vote_exact V (fun h=>hV h) b).mpr
      (hMarks.trans (Finset.card_le_card hInc))

def wholeRecordClock (p : Baire) : ClockedOracle := fun _ i=>some (p i)

theorem wholeRecordClock_stable (p : Baire) : OracleClockStable (wholeRecordClock p) :=
  fun i=>clockStable_const (some (p i))

theorem wholeRecordClock_covers (p : Baire) : OracleClockCovers (wholeRecordClock p) p :=
  fun _ _ h=>⟨0,h⟩

noncomputable def twoRecordPartialDecode (code : Expr) (p q : Baire) (n : ℕ) : Part Bool :=
  ⟨∃ F b,twoRecordDecodeFuel code F n (wholeRecordClock p) (wholeRecordClock q)=some b,
    fun h=>h.choose_spec.choose⟩

theorem twoRecordPartialDecode_at_fuel (code : Expr) (p q : Baire) (n : ℕ) (b : Bool) :
    b∈twoRecordPartialDecode code p q n ↔
    ∃ F,twoRecordDecodeFuel code F n (wholeRecordClock p) (wholeRecordClock q)=some b := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h.choose,h.choose_spec.choose_spec⟩
  · rintro ⟨G,hG⟩
    have h : ∃ F a,twoRecordDecodeFuel code F n (wholeRecordClock p) (wholeRecordClock q)=some a :=
      ⟨G,b,hG⟩
    refine ⟨h,?_⟩
    have hs := twoRecordDecodeFuel_stable code n (wholeRecordClock_stable p) (wholeRecordClock_stable q)
    have h₁ := hs (le_max_left h.choose G) _ h.choose_spec.choose_spec
    have h₂ := hs (le_max_right h.choose G) _ hG
    exact Option.some.inj (h₁.symm.trans h₂)

theorem twoRecordPartialDecode_correct (code : Expr) (p q : Baire) (n : ℕ) (b : Bool)
    (hcert : CertifiedTwoRecordBit code n p q b) : b∈twoRecordPartialDecode code p q n :=
  (twoRecordPartialDecode_at_fuel code p q n b).mpr
    (twoRecordDecodeFuel_of_certificate code n (wholeRecordClock_stable p) (wholeRecordClock_stable q)
      (wholeRecordClock_covers p) (wholeRecordClock_covers q) hcert)

end InvariantsUniversality.InvariantChoice.FiniteSlices

section

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices


/-- Least finite success, with an output reader at that very stage.
Status is zero precisely for acceptance; every stage itself is total. -/
def relativeLeastSuccess (status output : ℕ→ℕ) (n : ℕ) : Part ℕ :=
  (Nat.rfind fun t=>Part.some (status (Nat.pair n t)=0)).bind
    (fun t=>Part.some (output (Nat.pair n t)))

theorem relativeLeastSuccess_recursiveIn {O : Set (ℕ →. ℕ)} {status output : ℕ→ℕ}
    (hs : Nat.RecursiveIn O (fun p=>Part.some (status p)))
    (ho : Nat.RecursiveIn O (fun p=>Part.some (output p))) :
    Nat.RecursiveIn O (relativeLeastSuccess status output) := by
  apply nativeRecursiveIn_pointwise_eq (Nat.RecursiveIn.comp ho
    (Nat.RecursiveIn.pair ActualTotalRecursiveIn.id (Nat.RecursiveIn.rfind hs)))
  intro n
  simp [relativeLeastSuccess,Seq.seq,Functor.map,Bind.bind,Part.bind_map]

theorem relativeLeastSuccess_mem_iff {status output : ℕ→ℕ}
    (hUnique : ∀ n t u,status (Nat.pair n t)=0→status (Nat.pair n u)=0→
      output (Nat.pair n t)=output (Nat.pair n u)) (n a : ℕ) :
    a∈relativeLeastSuccess status output n ↔
      ∃ t,status (Nat.pair n t)=0 ∧ output (Nat.pair n t)=a := by
  constructor
  · intro h
    obtain ⟨t,ht,ha⟩:=Part.mem_bind_iff.mp h
    exact ⟨t,(by simpa using (Nat.rfind_spec ht)), (Part.mem_some_iff.mp ha).symm⟩
  · rintro ⟨t,ht,ha⟩
    have he : ∃ t,status (Nat.pair n t)=0 := ⟨t,ht⟩
    have hs : Nat.find he∈Nat.rfind (fun j=>Part.some (status (Nat.pair n j)=0)) := by
      apply Nat.mem_rfind.mpr
      exact ⟨Part.mem_some_iff.mpr (by simp [Nat.find_spec he]),fun {_} h=>
        Part.mem_some_iff.mpr (by simp [Nat.find_min he h])⟩
    exact Part.mem_bind_iff.mpr ⟨Nat.find he,hs,Part.mem_some_iff.mpr
      (((hUnique n _ _ (Nat.find_spec he) ht).trans ha).symm)⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices

end


open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def twoRecordNumericStatus (code : Expr) (p q : Baire) (a : ℕ) : ℕ :=
  if (twoRecordDecodeFuel code a.unpair.2 a.unpair.1 (wholeRecordClock p) (wholeRecordClock q)).isSome
  then 0 else 1

def twoRecordNumericOutput (code : Expr) (p q : Baire) (a : ℕ) : ℕ :=
  ((twoRecordDecodeFuel code a.unpair.2 a.unpair.1 (wholeRecordClock p) (wholeRecordClock q)).getD false).toNat

theorem twoRecordNumericSuccess_iff (code : Expr) (p q : Baire) (n t a : ℕ) :
    twoRecordNumericStatus code p q (Nat.pair n t)=0 ∧
      twoRecordNumericOutput code p q (Nat.pair n t)=a ↔
      ∃ b,twoRecordDecodeFuel code t n (wholeRecordClock p) (wholeRecordClock q)=Option.some b ∧ b.toNat=a := by
  simp only [twoRecordNumericStatus,twoRecordNumericOutput,Nat.unpair_pair]
  cases twoRecordDecodeFuel code t n (wholeRecordClock p) (wholeRecordClock q) <;> simp

theorem twoRecordNumericOutput_stable (code : Expr) (p q : Baire) (n t u : ℕ)
    (ht : twoRecordNumericStatus code p q (Nat.pair n t)=0)
    (hu : twoRecordNumericStatus code p q (Nat.pair n u)=0) :
    twoRecordNumericOutput code p q (Nat.pair n t)=twoRecordNumericOutput code p q (Nat.pair n u) := by
  obtain ⟨a,ha,ha'⟩ := (twoRecordNumericSuccess_iff code p q n t _).mp ⟨ht,rfl⟩
  obtain ⟨b,hb,hb'⟩ := (twoRecordNumericSuccess_iff code p q n u _).mp ⟨hu,rfl⟩
  have hab : a=b := Part.mem_unique
    ((twoRecordPartialDecode_at_fuel code p q n a).mpr ⟨t,ha⟩)
    ((twoRecordPartialDecode_at_fuel code p q n b).mpr ⟨u,hb⟩)
  rw [←ha',←hb',hab]

theorem twoRecordDecoder_as_relativeLeastSuccess (code : Expr) (p q : Baire) (n : ℕ) :
    relativeLeastSuccess (twoRecordNumericStatus code p q) (twoRecordNumericOutput code p q) n =
      (twoRecordPartialDecode code p q n).map Bool.toNat := by
  apply Part.ext
  intro a
  rw [relativeLeastSuccess_mem_iff (twoRecordNumericOutput_stable code p q),Part.mem_map_iff]
  simp_rw [twoRecordNumericSuccess_iff,twoRecordPartialDecode_at_fuel]
  exact ⟨fun ⟨t,b,hb,ha⟩=>⟨b,⟨t,hb⟩,ha⟩,fun ⟨b,⟨t,hb⟩,ha⟩=>⟨t,b,hb,ha⟩⟩

/-- Exact numerical endpoint for the already checked partial
two-record decoder. The separate finite-step realizers are explicit
parameters; no totality of the decoded stream is required. -/
theorem twoRecordDecoder_recursiveIn_of_finite_clock {O : Set (ℕ→.ℕ)}
    (code : Expr) (p q : Baire)
    (hStatus : Nat.RecursiveIn O (fun a=>Part.some (twoRecordNumericStatus code p q a)))
    (hOutput : Nat.RecursiveIn O (fun a=>Part.some (twoRecordNumericOutput code p q a))) :
    Nat.RecursiveIn O (fun n=>(twoRecordPartialDecode code p q n).map Bool.toNat) :=
  nativeRecursiveIn_pointwise_eq (relativeLeastSuccess_recursiveIn hStatus hOutput)
    (twoRecordDecoder_as_relativeLeastSuccess code p q)

end InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

abbrev PhysicalDecoderPath := List (Fin 64)

/-- The path stores the most recent child first. Each query to a
derived record uses the same genuine clock and finite read table. -/
def pointReadAlong (code : Expr) (p : Baire) (F : ℕ) :
    PhysicalDecoderPath→ℕ→Option ℕ
  | [],i => some (p i)
  | s::path,i => evalFuelOnPartialOracle (pointReadAlong code p F path) F code (Nat.pair s.val i)

def clockReadAlong (code : Expr) (p : Baire) (path : PhysicalDecoderPath) : ClockedOracle :=
  fun F i=>pointReadAlong code p F path i

@[simp] theorem clockReadAlong_nil (code : Expr) (p : Baire) :
    clockReadAlong code p []=wholeRecordClock p := rfl

@[simp] theorem clockReadAlong_cons (code : Expr) (p : Baire)
    (s : Fin 64) (path : PhysicalDecoderPath) :
    clockReadAlong code p (s::path)=clockedChildRecord code s (clockReadAlong code p path) := rfl

theorem clockReadAlong_stable (code : Expr) (p : Baire) (path : PhysicalDecoderPath) :
    OracleClockStable (clockReadAlong code p path) := by
  induction path with
  | nil => exact wholeRecordClock_stable p
  | cons s path ih => exact clockedChildRecord_stable code s ih

/-- Defunctionalized query state on numerical lineage and depth; it
is literally the original clocked two-record decoder. -/
def twoRecordDecodeAlong (code : Expr) (p q : Baire) (F n : ℕ) (path : PhysicalDecoderPath) :
    Option Bool := twoRecordDecodeFuel code F n (clockReadAlong code p path) (clockReadAlong code q path)

@[simp] theorem twoRecordDecodeAlong_nil (code : Expr) (p q : Baire) (F n : ℕ) :
    twoRecordDecodeAlong code p q F n []=twoRecordDecodeFuel code F n (wholeRecordClock p) (wholeRecordClock q) := rfl

@[simp] theorem twoRecordDecodeAlong_zero (code : Expr) (p q : Baire) (F : ℕ) (path : PhysicalDecoderPath) :
    twoRecordDecodeAlong code p q F 0 path=
      (binaryOracleAnswer (pointReadAlong code p F path 0)).bind fun a=>
        (binaryOracleAnswer (pointReadAlong code q F path 0)).bind fun b=>some (Bool.xor a b) := rfl

@[simp] theorem twoRecordDecodeAlong_succ (code : Expr) (p q : Baire) (F n : ℕ)
    (path : PhysicalDecoderPath) :
    twoRecordDecodeAlong code p q F (n+1) path=
      majorityVote (fun s=>twoRecordDecodeAlong code p q F n (s::path)) := rfl

/-- The verifier only has to certify 33 successful child conclusions.
It must neither certify divergence nor evaluate the other 31. -/
theorem twoRecordDecodeAlong_vote_witness (code : Expr) (p q : Baire)
    (F n : ℕ) (path : PhysicalDecoderPath) (b : Bool) :
    twoRecordDecodeAlong code p q F (n+1) path=some b ↔
      33≤(Finset.univ.filter (fun s : Fin 64=>twoRecordDecodeAlong code p q F n (s::path)=some b)).card :=
  majorityVote_exact _ _

end InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- Finite demanded reads approximate even an already partial
intermediate record: no fictitious value fills its unreturned slots. -/
theorem partialOracle_clockCovers_partial {v : ClockedOracle} {p : ℕ→Option ℕ}
    (hs : OracleClockStable v) (hc : ∀ i,ClockCovers (fun F=>v F i) (p i))
    (F : ℕ) (c : Expr) (i : ℕ) :
    ClockCovers (fun G=>evalFuelOnPartialOracle (v G) F c i) (evalFuelOnPartialOracle p F c i) := by
  induction F generalizing c i with
  | zero => intro a ha; contradiction
  | succ F ih =>
    have hh := partialOracle_fixed_eval_clockStable hs F
    cases c with
    | zero | succ | left | right => exact fun _ h=>⟨0,h⟩
    | oracle => exact hc i
    | pair a b =>
      exact ClockCovers.bind (hh a i)
        (fun _=>fun {_G _H} h=>extends_bind (hh b i h) (fun _=>extends_refl _)) (ih a i)
        (fun _=>ClockCovers.bind (hh b i) (fun _=>clockStable_const _)
          (ih b i) (fun _ _ h=>⟨0,h⟩))
    | comp a b =>
      exact ClockCovers.bind (hh b i) (hh a) (ih b i) (ih a)
    | prim a b =>
      simp only [evalFuelOnPartialOracle]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n with
      | zero => exact ih a x
      | succ n =>
        exact ClockCovers.bind (hh (.prim a b) (Nat.pair x n))
          (fun r=>hh b (Nat.pair x (Nat.pair n r))) (ih (.prim a b) (Nat.pair x n))
          (fun r=>ih b (Nat.pair x (Nat.pair n r)))
    | mu a =>
      exact boundedSearch_clockCovers (fun j=>hh a (Nat.pair i j))
        (fun j=>ih a (Nat.pair i j)) (F+1) 0

/-- Independent physical root window K, separated from execution
clock F. The finite evaluator has no access to roots beyond K. -/
def finiteReadAlong (code : Expr) (p : Baire) (F K : ℕ) :
    PhysicalDecoderPath→ℕ→Option ℕ
  | [],i => if i<K then some (p i) else none
  | s::path,i => evalFuelOnPartialOracle (finiteReadAlong code p F K path) F code (Nat.pair s.val i)

theorem finiteReadAlong_stable (code : Expr) (p : Baire) (F : ℕ) (path : PhysicalDecoderPath) :
    OracleClockStable (fun K=>finiteReadAlong code p F K path) := by
  induction path with
  | nil =>
    intro i J K hJK a ha
    change (if i<J then some (p i) else none)=some a at ha
    by_cases hi : i<J
    · simpa [finiteReadAlong,hi.trans_le hJK,hi] using ha
    · simp [hi] at ha
  | cons s path ih => exact fun i=>partialOracle_fixed_eval_clockStable ih F code _

theorem finiteReadAlong_extends (code : Expr) (p : Baire) (F K : ℕ) (path : PhysicalDecoderPath) (i : ℕ) :
    SuccessExtends (finiteReadAlong code p F K path i) (pointReadAlong code p F path i) := by
  induction path generalizing i with
  | nil =>
    intro a ha
    by_cases hi : i<K
    · simpa [finiteReadAlong,pointReadAlong,hi] using ha
    · simp [finiteReadAlong,hi] at ha
  | cons s path ih =>
    exact evalFuelOnPartialOracle_extends ih (le_refl F) code (Nat.pair s.val i)

theorem finiteReadAlong_covers (code : Expr) (p : Baire) (F : ℕ) (path : PhysicalDecoderPath) (i : ℕ) :
    ClockCovers (fun K=>finiteReadAlong code p F K path i) (pointReadAlong code p F path i) := by
  induction path generalizing i with
  | nil =>
    intro a ha
    refine ⟨i+1,?_⟩
    simpa [finiteReadAlong,pointReadAlong,Nat.lt_succ_self] using ha
  | cons s path ih =>
    exact partialOracle_clockCovers_partial (finiteReadAlong_stable code p F path) ih F code _

def finiteTwoRecordDecodeAlong (code : Expr) (p q : Baire) (F K : ℕ) :
    ℕ→PhysicalDecoderPath→Option Bool
  | 0,path =>
    (binaryOracleAnswer (finiteReadAlong code p F K path 0)).bind fun a=>
      (binaryOracleAnswer (finiteReadAlong code q F K path 0)).bind fun b=>some (Bool.xor a b)
  | n+1,path =>
    majorityVote (fun s=>finiteTwoRecordDecodeAlong code p q F K n (s::path))

theorem finiteTwoRecordDecodeAlong_stable (code : Expr) (p q : Baire) (F n : ℕ)
    (path : PhysicalDecoderPath) :
    ClockStable (fun K=>finiteTwoRecordDecodeAlong code p q F K n path) := by
  induction n generalizing path with
  | zero =>
    intro J K hJK
    exact extends_bind (binaryOracleAnswer_extends (finiteReadAlong_stable code p F path 0 hJK))
      (fun a=>extends_bind (binaryOracleAnswer_extends (finiteReadAlong_stable code q F path 0 hJK))
        (fun _=>extends_refl _))
  | succ n ih =>
    intro J K hJK
    exact majorityVote_extends (fun s=>ih (s::path) hJK)

theorem finiteTwoRecordDecodeAlong_extends (code : Expr) (p q : Baire) (F K n : ℕ)
    (path : PhysicalDecoderPath) :
    SuccessExtends (finiteTwoRecordDecodeAlong code p q F K n path) (twoRecordDecodeAlong code p q F n path) := by
  induction n generalizing path with
  | zero =>
    exact extends_bind (binaryOracleAnswer_extends (finiteReadAlong_extends code p F K path 0))
      (fun a=>extends_bind (binaryOracleAnswer_extends (finiteReadAlong_extends code q F K path 0))
        (fun _=>extends_refl _))
  | succ n ih =>
    exact majorityVote_extends (fun s=>ih (s::path))

theorem finiteTwoRecordDecodeAlong_covers (code : Expr) (p q : Baire) (F n : ℕ)
    (path : PhysicalDecoderPath) :
    ClockCovers (fun K=>finiteTwoRecordDecodeAlong code p q F K n path) (twoRecordDecodeAlong code p q F n path) := by
  induction n generalizing path with
  | zero =>
    intro b hb
    simp only [twoRecordDecodeAlong_zero] at hb
    cases hp : binaryOracleAnswer (pointReadAlong code p F path 0) with
    | none => rw [hp] at hb; contradiction
    | some a =>
      cases hq : binaryOracleAnswer (pointReadAlong code q F path 0) with
      | none => rw [hp,hq] at hb; contradiction
      | some c =>
        obtain ⟨J,hJ⟩ := finiteReadAlong_covers code p F path 0 a.toNat
          ((binaryOracleAnswer_eq _ _).mp hp)
        obtain ⟨K,hK⟩ := finiteReadAlong_covers code q F path 0 c.toNat
          ((binaryOracleAnswer_eq _ _).mp hq)
        have h1 := finiteReadAlong_stable code p F path 0 (le_max_left J K) _ hJ
        have h2 := finiteReadAlong_stable code q F path 0 (le_max_right J K) _ hK
        refine ⟨max J K,?_⟩
        simp only [finiteTwoRecordDecodeAlong,
          (binaryOracleAnswer_eq _ _).mpr h1,(binaryOracleAnswer_eq _ _).mpr h2]
        simpa only [hp,hq] using hb
  | succ n ih =>
    intro b hb
    have hB := (twoRecordDecodeAlong_vote_witness code p q F n path b).mp hb
    let v (K : ℕ) (s : Fin 64) := finiteTwoRecordDecodeAlong code p q F K n (s::path)
    have hIn : (Finset.univ.filter (fun s : Fin 64=>twoRecordDecodeAlong code p q F n (s::path)=some b))
        ⊆ eventualVotes v b := by
      intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ih (s::path) b (Finset.mem_filter.mp hs).2⟩
    exact (finite_dovetail_vote_exact v (fun h s=>finiteTwoRecordDecodeAlong_stable code p q F n _ h) b).mpr
      (hB.trans (Finset.card_le_card hIn))

theorem twoRecordPartialDecode_finite_root_window (code : Expr) (p q : Baire) (n : ℕ) (b : Bool) :
    b∈twoRecordPartialDecode code p q n ↔
      ∃ F K,finiteTwoRecordDecodeAlong code p q F K n []=some b := by
  rw [twoRecordPartialDecode_at_fuel]
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨K,hK⟩ := finiteTwoRecordDecodeAlong_covers code p q F n [] b hF
    exact ⟨F,K,hK⟩
  · rintro ⟨F,K,hK⟩
    exact ⟨F,finiteTwoRecordDecodeAlong_extends code p q F K n [] b hK⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices

section

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

/-- One numerical register carries all genuinely queried data of both
root prefixes, in oldest-to-newest nested-pair order. -/
def pairedRootPrefixPack (p q : ℕ→ℕ) : ℕ→ℕ
  | 0 => 0
  | n+1 => Nat.pair (pairedRootPrefixPack p q n) (Nat.pair (p n) (q n))

def rootPairOracleBank (p q : ℕ→ℕ) : Set (ℕ→.ℕ) :=
  {fun i=>Part.some (p i), fun i=>Part.some (q i)}

theorem pairedRootPrefixPack_recursiveIn (p q : ℕ→ℕ) :
    Nat.RecursiveIn (rootPairOracleBank p q) (fun n=>Part.some (pairedRootPrefixPack p q n)) := by
  let O := rootPairOracleBank p q
  have hp : Nat.RecursiveIn O (fun n=>Part.some (p n)) :=
    .oracle _ (show (fun n=>Part.some (p n))∈O from Or.inl rfl)
  have hq : Nat.RecursiveIn O (fun n=>Part.some (q n)) :=
    .oracle _ (show (fun n=>Part.some (q n))∈O from Or.inr rfl)
  let body : ℕ→.ℕ := fun a=>
    Part.some (Nat.pair a.unpair.2.unpair.2 (Nat.pair (p a.unpair.2.unpair.1) (q a.unpair.2.unpair.1)))
  have hBody : Nat.RecursiveIn O body := by
    apply nativeRecursiveIn_pointwise_eq (Nat.RecursiveIn.pair
      (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.right)
      (Nat.RecursiveIn.comp (Nat.RecursiveIn.pair hp hq)
        (Nat.RecursiveIn.comp Nat.RecursiveIn.left Nat.RecursiveIn.right)))
    intro n
    simp [body,Seq.seq,Functor.map,Bind.bind]
  have hZ : Nat.RecursiveIn O (fun _=>Part.some 0) := Nat.RecursiveIn.zero
  let g : ℕ→.ℕ := fun n=>Part.some (Nat.pair 0 n)
  have hG : Nat.RecursiveIn O g := by
    apply nativeRecursiveIn_pointwise_eq (Nat.RecursiveIn.pair hZ ActualTotalRecursiveIn.id)
    intro n
    simp [g,Seq.seq,Functor.map]
  apply nativeRecursiveIn_pointwise_eq
    (Nat.RecursiveIn.comp (Nat.RecursiveIn.prec hZ hBody) hG)
  intro n
  have hh (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
          (fun y IH=>IH.bind (fun i=>body (Nat.pair a (Nat.pair y i)))) n =
        Part.some (pairedRootPrefixPack p q n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>body (Nat.pair a (Nat.pair y i)))) n).bind
          (fun i=>body (Nat.pair a (Nat.pair n i))) = _
      rw [ih]
      simp [body,pairedRootPrefixPack]
  simpa [g,Bind.bind] using hh 0 n

end InvariantsUniversality.InvariantChoice.FiniteSlices

end

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def pairedRootPackRead (K data i : ℕ) : ℕ :=
  Nat.unpair (((fun n : ℕ=>n.unpair.1)^[K-(i+1)]) data) |>.2

theorem pairedRootPackRead_exact (p q : Baire) (K i : ℕ) (hi : i<K) :
    pairedRootPackRead K (pairedRootPrefixPack p q K) i=Nat.pair (p i) (q i) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases h : i=K
    · subst i
      simp [pairedRootPackRead,pairedRootPrefixPack]
    · have h' : i<K := by omega
      have he : K+1-(i+1)=K-(i+1)+1 := by omega
      simpa only [pairedRootPackRead,he,Function.iterate_succ_apply,pairedRootPrefixPack,
        Nat.unpair_pair] using ih h'

theorem finiteReadAlong_root_prefix (code : Expr) (p q : Baire) (F K : ℕ)
    (h : ∀ i<K,p i=q i) (path : PhysicalDecoderPath) (i : ℕ) :
    finiteReadAlong code p F K path i=finiteReadAlong code q F K path i := by
  induction path generalizing i with
  | nil =>
    by_cases hi : i<K
    · simp [finiteReadAlong,hi,h i hi]
    · simp [finiteReadAlong,hi]
  | cons s path ih =>
    have he : finiteReadAlong code p F K path=finiteReadAlong code q F K path := funext ih
    rw [finiteReadAlong,finiteReadAlong,he]

theorem finiteTwoRecordDecodeAlong_root_prefix (code : Expr) (p q p' q' : Baire) (F K n : ℕ)
    (hp : ∀ i<K,p i=p' i) (hq : ∀ i<K,q i=q' i) (path : PhysicalDecoderPath) :
    finiteTwoRecordDecodeAlong code p q F K n path=finiteTwoRecordDecodeAlong code p' q' F K n path := by
  induction n generalizing path with
  | zero =>
    rw [finiteTwoRecordDecodeAlong,finiteTwoRecordDecodeAlong,
      finiteReadAlong_root_prefix code p p' F K hp,finiteReadAlong_root_prefix code q q' F K hq]
  | succ n ih =>
    have he : (fun s : Fin 64=>finiteTwoRecordDecodeAlong code p q F K n (s::path))=
        (fun s : Fin 64=>finiteTwoRecordDecodeAlong code p' q' F K n (s::path)) := funext (fun s=>ih _)
    rw [finiteTwoRecordDecodeAlong,finiteTwoRecordDecodeAlong,he]

/-- Entire remaining finite decoding operation is now oracle-free.
The input consists only of the two prefetched finite root records,
the clock, the requested depth, and one fixed program. -/
def packedSnapshotDecode (code : Expr) (F K n data : ℕ) : Option Bool :=
  finiteTwoRecordDecodeAlong code (fun i=>(pairedRootPackRead K data i).unpair.1)
    (fun i=>(pairedRootPackRead K data i).unpair.2) F K n []

theorem packedSnapshotDecode_exact (code : Expr) (p q : Baire) (F K n : ℕ) :
    packedSnapshotDecode code F K n (pairedRootPrefixPack p q K)=
      finiteTwoRecordDecodeAlong code p q F K n [] := by
  unfold packedSnapshotDecode
  apply finiteTwoRecordDecodeAlong_root_prefix
  · intro i hi
    rw [pairedRootPackRead_exact p q K i hi,Nat.unpair_pair]
  · intro i hi
    rw [pairedRootPackRead_exact p q K i hi,Nat.unpair_pair]

theorem twoRecordPartialDecode_packed_snapshot (code : Expr) (p q : Baire) (n : ℕ) (b : Bool) :
    b∈twoRecordPartialDecode code p q n ↔
      ∃ F K,packedSnapshotDecode code F K n (pairedRootPrefixPack p q K)=some b := by
  simp_rw [packedSnapshotDecode_exact]
  exact twoRecordPartialDecode_finite_root_window code p q n b

end InvariantsUniversality.InvariantChoice.FiniteSlices

open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

def pureSnapshotResult (code : Expr) (input : ℕ) : Option Bool :=
  let (stage,data) := input.unpair
  let (n,clocks) := stage.unpair
  let (F,K) := clocks.unpair
  packedSnapshotDecode code F K n data

def pureSnapshotStatus (code : Expr) (input : ℕ) : ℕ :=
  if (pureSnapshotResult code input).isSome then 0 else 1
def pureSnapshotOutput (code : Expr) (input : ℕ) : ℕ :=
  ((pureSnapshotResult code input).getD false).toNat

def executeSnapshotInput (p q : Baire) (stage : ℕ) : ℕ :=
  Nat.pair stage (pairedRootPrefixPack p q stage.unpair.2.unpair.2)

theorem executeSnapshotInput_recursiveIn (p q : Baire) :
    Nat.RecursiveIn (rootPairOracleBank p q) (fun n=>Part.some (executeSnapshotInput p q n)) := by
  apply nativeRecursiveIn_pointwise_eq (Nat.RecursiveIn.pair ActualTotalRecursiveIn.id
    (Nat.RecursiveIn.comp (pairedRootPrefixPack_recursiveIn p q)
      (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.right)))
  intro n
  simp [executeSnapshotInput,Seq.seq,Functor.map,Bind.bind]

private theorem recursiveIn_noOracle_mono {f : ℕ→.ℕ} (h : Nat.RecursiveIn ∅ f)
    (O : Set (ℕ→.ℕ)) : Nat.RecursiveIn O f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g h => exact False.elim h
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ih => exact .rfind ih

theorem pureSnapshotResult_actual_iff (code : Expr) (p q : Baire) (n : ℕ) (b : Bool) :
    b∈twoRecordPartialDecode code p q n ↔
      ∃ t,pureSnapshotResult code (executeSnapshotInput p q (Nat.pair n t))=some b := by
  rw [twoRecordPartialDecode_packed_snapshot]
  constructor
  · rintro ⟨F,K,h⟩
    exact ⟨Nat.pair F K,by simpa [pureSnapshotResult,executeSnapshotInput] using h⟩
  · intro h
    obtain ⟨t,ht⟩:=h
    cases hT : t.unpair with
    | mk F K =>
      refine ⟨F,K,?_⟩
      simpa [pureSnapshotResult,executeSnapshotInput,hT] using ht

theorem pureSnapshot_register_success (code : Expr) (p q : Baire) (n t a : ℕ) :
    pureSnapshotStatus code (executeSnapshotInput p q (Nat.pair n t))=0 ∧
      pureSnapshotOutput code (executeSnapshotInput p q (Nat.pair n t))=a ↔
      ∃ b,pureSnapshotResult code (executeSnapshotInput p q (Nat.pair n t))=some b ∧ b.toNat=a := by
  simp only [pureSnapshotStatus,pureSnapshotOutput]
  cases pureSnapshotResult code (executeSnapshotInput p q (Nat.pair n t)) <;> simp

/-- All genuine oracle logic is discharged. The only hypothesis left
for the literal Turing program is ordinary, no-oracle execution of
the finite packed snapshot's status and numerical output. -/
theorem twoRecordDecoder_recursiveIn_of_ordinary_snapshot (code : Expr) (p q : Baire)
    (hStatus : Nat.RecursiveIn ∅ (fun r=>Part.some (pureSnapshotStatus code r)))
    (hOutput : Nat.RecursiveIn ∅ (fun r=>Part.some (pureSnapshotOutput code r))) :
    Nat.RecursiveIn (rootPairOracleBank p q) (fun n=>(twoRecordPartialDecode code p q n).map Bool.toNat) := by
  let status n := pureSnapshotStatus code (executeSnapshotInput p q n)
  let output n := pureSnapshotOutput code (executeSnapshotInput p q n)
  have hs : Nat.RecursiveIn (rootPairOracleBank p q) (fun r=>Part.some (status r)) :=
    nativeRecursiveIn_pointwise_eq
      (Nat.RecursiveIn.comp (recursiveIn_noOracle_mono hStatus _) (executeSnapshotInput_recursiveIn p q))
      (fun n=>by simp [status,Bind.bind])
  have ho : Nat.RecursiveIn (rootPairOracleBank p q) (fun r=>Part.some (output r)) :=
    nativeRecursiveIn_pointwise_eq
      (Nat.RecursiveIn.comp (recursiveIn_noOracle_mono hOutput _) (executeSnapshotInput_recursiveIn p q))
      (fun n=>by simp [output,Bind.bind])
  apply nativeRecursiveIn_pointwise_eq (relativeLeastSuccess_recursiveIn hs ho)
  intro n
  apply Part.ext
  intro a
  have hUnique (n t u : ℕ) (ht : status (Nat.pair n t)=0) (hu : status (Nat.pair n u)=0) :
      output (Nat.pair n t)=output (Nat.pair n u) := by
    obtain ⟨b,hb,hbo⟩ := (pureSnapshot_register_success code p q n t _).mp ⟨ht,rfl⟩
    obtain ⟨d,hd,hdo⟩ := (pureSnapshot_register_success code p q n u _).mp ⟨hu,rfl⟩
    have e : b=d := Part.mem_unique ((pureSnapshotResult_actual_iff code p q n b).mpr ⟨t,hb⟩)
      ((pureSnapshotResult_actual_iff code p q n d).mpr ⟨u,hd⟩)
    change pureSnapshotOutput code (executeSnapshotInput p q (Nat.pair n t))=
      pureSnapshotOutput code (executeSnapshotInput p q (Nat.pair n u))
    rw [←hbo,←hdo,e]
  rw [relativeLeastSuccess_mem_iff hUnique,Part.mem_map_iff]
  simp only [status,output,pureSnapshot_register_success,pureSnapshotResult_actual_iff]
  exact ⟨fun ⟨t,b,hb,ha⟩=>⟨b,⟨t,hb⟩,ha⟩,fun ⟨b,⟨t,hb⟩,ha⟩=>⟨t,b,hb,ha⟩⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices
