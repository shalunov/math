import SINWordScan16410
import SINDyadicRadius16410

/-! A coded dyadic weighted-word cut on the original group carrier. A
common denominator is witnessed by disjoint allocated numerator blocks.
The graph is not asserted to be a metric prior to the contraction,
concatenation and arithmetic proofs. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4100000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

private theorem dCartesian (M : ZFCModel.{0}) (a b p : Nat) :
    M.D (fun s => M.Product (s a) (s b) (s p)) := by
  unfold Sets.Product
  sets16410

/-- The coefficient of each factor is 1 over its genuine denominator.
The pieces partition the whole displayed numerator, with no
unallocated slot and no overlap. -/
def WordAllocation (M : ZFCModel.{0}) (powers levels n numerator denominator alloc : M.obj) : Prop :=
  (∀ i j, M.atPair alloc i j → M.mem i n ∧ M.mem j numerator) ∧
  (∀ j, M.mem j numerator → ∃ i, M.mem i n ∧ M.atPair alloc i j ∧
    ∀ k, M.mem k n → M.atPair alloc k j → k = i) ∧
  ∀ i k d, M.mem i n → M.atPair levels i k → M.atPair powers k d →
    ∃ B P, (∀ j, M.mem j B ↔ M.mem j numerator ∧ M.atPair alloc i j) ∧
      M.Product B d P ∧ M.Equinum P denominator

theorem dWordAllocation (M : ZFCModel.{0}) (powers levels n numerator denominator alloc : Nat) :
    M.D (fun s => WordAllocation M (s powers) (s levels) (s n) (s numerator) (s denominator) (s alloc)) := by
  unfold WordAllocation
  repeat first | apply dCartesian | apply D.equi | apply D.atPair | apply D.both |
    apply D.atom | apply D.equal | apply D.iff | apply D.imp | apply D.every | apply D.some

/-- Internal finite sequence of actual group elements, each in the
matched cube-basis neighborhood, with actual unique product. -/
def WeightedWord (M : ZFCModel.{0}) (O ω A mul e basis powers x num den : M.obj) : Prop :=
  ∃ n l levels alloc, M.mem n ω ∧ M.Map l n A ∧ M.Map levels n ω ∧
    RawWordValue M A mul e O l n x ∧
    (∀ i a k U, M.mem i n → M.atPair l i a → M.atPair levels i k →
      M.atPair basis k U → M.mem a U) ∧ WordAllocation M powers levels n num den alloc

theorem dWeightedWord (M : ZFCModel.{0}) (O ω A mul e basis powers x num den : Nat) :
    M.D (fun s => WeightedWord M (s O) (s ω) (s A) (s mul) (s e) (s basis)
      (s powers) (s x) (s num) (s den)) := by
  unfold WeightedWord
  repeat first | apply dWordAllocation | apply dRawWordValue | apply D.graph | apply D.atPair |
    apply D.atom | apply D.some | apply D.every | apply D.both | apply D.imp

/-- Strict cross-multiplication comparison allowing a zero numerator
on the left. This is not the external rational type. -/
def CostLT (M : ZFCModel.{0}) (a b c d : M.obj) : Prop :=
  ∃ P Q, M.Product a d P ∧ M.Product c b Q ∧ M.AtMost P Q ∧ ¬M.AtMost Q P

theorem dCostLT (M : ZFCModel.{0}) (a b c d : Nat) :
    M.D (fun s => CostLT M (s a) (s b) (s c) (s d)) := by
  unfold CostLT
  repeat first | apply dCartesian | apply D.atMost | apply D.both | apply D.some | apply D.neg

def WordCut (M : ZFCModel.{0}) (O ω A mul e basis powers x qnum qden : M.obj) : Prop :=
  ∃ a b, M.mem a ω ∧ M.mem b ω ∧ b ≠ O ∧
    WeightedWord M O ω A mul e basis powers x a b ∧ CostLT M a b qnum qden

theorem dWordCut (M : ZFCModel.{0}) (O ω A mul e basis powers x qnum qden : Nat) :
    M.D (fun s => WordCut M (s O) (s ω) (s A) (s mul) (s e) (s basis)
      (s powers) (s x) (s qnum) (s qden)) := by
  unfold WordCut
  repeat first | apply dWeightedWord | apply dCostLT | apply D.both | apply D.some |
    apply D.equal | apply D.atom | apply D.neg

/-- Every group's actual one-object radius cut graph. The existence of
this graph makes no separation, metric triangle or completeness claim. -/
theorem word_cut_graph (G : GroupCode M) (basis powers : M.obj) :
    ∃ R, ∀ x, M.mem x G.carrier → ∀ q : Radius M,
      M.atPair R x (M.ordered q.num q.den) ↔
      WordCut M M.empty M.omega G.carrier G.mul G.id basis powers x q.num q.den := by
  obtain ⟨P,hP⟩ := M.cartesian M.omega M.omega
  let pars := push M.empty (push M.omega (push G.carrier (push G.mul
    (push G.id (push basis (M.env powers))))))
  obtain ⟨R,hR⟩ := M.relate G.carrier P pars
    (fun s => ∃ a b, s 1 = M.ordered a b ∧
      WordCut M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0) a b)
    (by
      apply D.some
      apply D.some
      exact (D.orderedEq M 3 1 0).both (dWordCut M 7 8 9 10 11 12 13 2 1 0))
  refine ⟨R,fun x hx q => ?_⟩
  have qP := (hP (M.ordered q.num q.den)).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  refine (hR.2 _ _ hx qP).trans ⟨?_,?_⟩
  · rintro ⟨a,b,e,h⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact h
  · exact fun h => ⟨q.num,q.den,rfl,h⟩

private theorem empty_map (A : M.obj) : M.Map M.empty M.empty A :=
  ⟨fun _ h => (M.laws.empty_spec _ h).elim,fun _ h => (M.laws.empty_spec _ h).elim⟩

private theorem positive_has_member {n : M.obj} (h : n ≠ M.empty) :
    ∃ x, M.mem x n := by
  apply Classical.byContradiction
  intro n₀
  apply h
  exact M.laws.ext _ _ fun x => ⟨fun p => (n₀ ⟨x,p⟩).elim,
    fun p => (M.laws.empty_spec _ p).elim⟩

/-- Zero genuinely belongs to every positive-rational cut: length zero,
empty allocation, and the actual internal empty product. -/
theorem word_cut_identity (G : GroupCode M) (basis powers : M.obj) (q : Radius M) :
    WordCut M M.empty M.omega G.carrier G.mul G.id basis powers G.id q.num q.den := by
  have zω := M.laws.infinity.1.1
  have oω : M.mem M.one M.omega := M.laws.infinity.1.2 _ zω
  obtain ⟨p,hp⟩ := word_scan_exists G zω (empty_map G.carrier)
  have final₀ : WordValue G M.empty M.empty G.id := by
    have h0 : M.mem M.empty (M.succ M.empty) := (M.mem_succ _ _).mpr (.inr rfl)
    exact ⟨p,hp,hp.start ▸ (hp.map.2 _ h0).2⟩
  refine ⟨M.empty,M.one,zω,oω,M.succ_ne M.empty,?_,?_⟩
  · refine ⟨M.empty,M.empty,M.empty,M.empty,zω,empty_map _,empty_map _,
      (raw_word_value G zω (empty_map G.carrier)).mpr final₀,?_ ,?_⟩
    · exact fun _ _ _ _ h => (M.laws.empty_spec _ h).elim
    · exact ⟨fun _ _ h => (M.laws.empty_spec _ h).elim,
        fun _ h => (M.laws.empty_spec _ h).elim,fun _ _ _ h => (M.laws.empty_spec _ h).elim⟩
  · obtain ⟨P,hP⟩ := M.cartesian M.empty q.den
    obtain ⟨Q,hQ⟩ := M.cartesian q.num M.one
    obtain ⟨a,ha⟩ := positive_has_member q.numPos
    have hQn := (hQ (M.ordered a M.empty)).mpr
      ⟨a,M.empty,ha,(M.mem_succ _ _).mpr (.inr rfl),rfl⟩
    have none (z : M.obj) (hz : M.mem z P) : False := by
      obtain ⟨x,_,hx,_,_⟩ := (hP z).mp hz
      exact M.laws.empty_spec x hx
    refine ⟨P,Q,hP,hQ,sub_bound (fun x hx => (none x hx).elim),?_⟩
    rintro ⟨r,hr,_⟩
    exact none _ (hr.2 _ hQn).1

end IU16410.SINMetric

#print axioms IU16410.SINMetric.dWordAllocation
#print axioms IU16410.SINMetric.dWeightedWord
#print axioms IU16410.SINMetric.dWordCut
#print axioms IU16410.SINMetric.word_cut_graph
#print axioms IU16410.SINMetric.word_cut_identity
