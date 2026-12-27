import DouchaRationalScan16410
import DouchaFactorSplit16410
import SINWordScan16410

/-! Paired model-finite factorizations and their rational budgets.
Both columns evaluate in the actual ambient GroupCode. No reduction,
non-shortening, or pseudometric law is inferred from this representation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000

namespace IU16410.DouchaMixed
open ZFCModel SINMetric DouchaRoster
variable {M : ZFCModel.{0}}

def EmbeddedCut (M : ZFCModel.{0}) (L R f g d x y a b : M.obj) : Prop :=
  ∃ u v, M.mem u L ∧ M.mem v R ∧ M.atPair f u x ∧ M.atPair g v y ∧ CutTest M d u v a b

theorem dEmbeddedCut (M : ZFCModel.{0}) (L R f g d x y a b : Nat) :
    M.D (fun s => EmbeddedCut M (s L) (s R) (s f) (s g) (s d) (s x) (s y) (s a) (s b)) := by
  unfold EmbeddedCut
  repeat first | apply dCutTest | apply D.atom | apply D.atPair | apply D.both | apply D.some

/-- The mixed cut has source L × R. The R,L summand uses that
same graph with its arguments reversed, not a second supplied law. -/
def PairedRow (M : ZFCModel.{0}) (o z L R f g d h B x y c : M.obj) : Prop :=
  ∃ a b, c = M.ordered a b ∧ IsRadius M o z a b ∧
    (EmbeddedCut M L L f f d x y a b ∨
     EmbeddedCut M R R g g h x y a b ∨
     EmbeddedCut M L R f g B x y a b ∨
     EmbeddedCut M L R f g B y x a b)

theorem dPairedRow (M : ZFCModel.{0}) (o z L R f g d h B x y c : Nat) :
    M.D (fun s => PairedRow M (s o) (s z) (s L) (s R) (s f) (s g)
      (s d) (s h) (s B) (s x) (s y) (s c)) := by
  unfold PairedRow
  repeat first | apply dIsRadius | apply dEmbeddedCut | apply D.orderedEq |
    apply D.either | apply D.both | apply D.some

def AllRows (M : ZFCModel.{0}) (o z L R f g d h B n l r e : M.obj) : Prop :=
  ∀ i x y c, M.mem i n → M.atPair l i x → M.atPair r i y → M.atPair e i c →
    PairedRow M o z L R f g d h B x y c

theorem dAllRows (M : ZFCModel.{0}) (o z L R f g d h B n l r e : Nat) :
    M.D (fun s => AllRows M (s o) (s z) (s L) (s R) (s f) (s g)
      (s d) (s h) (s B) (s n) (s l) (s r) (s e)) := by
  unfold AllRows
  repeat first | apply dPairedRow | apply D.atom | apply D.atPair | apply D.imp | apply D.every

def TapeCode (M : ZFCModel.{0}) (o z one Q n m e p : M.obj) : Prop :=
  m = M.succ n ∧ M.Map p m Q ∧ (∃ w, w = M.ordered z one ∧ M.atPair p z w) ∧
    ∀ i j x y t, M.mem i n → j = M.succ i → M.atPair p i x → M.atPair e i y →
      M.atPair p j t → BudgetStep M o z one x y t

theorem dTapeCode (M : ZFCModel.{0}) (o z one Q n m e p : Nat) :
    M.D (fun s => TapeCode M (s o) (s z) (s one) (s Q) (s n) (s m) (s e) (s p)) := by
  unfold TapeCode
  repeat first | apply dBudgetStep | apply D.graph | apply D.succEq | apply D.orderedEq |
    apply D.atom | apply D.atPair | apply D.both | apply D.some | apply D.every | apply D.imp

theorem tape_code_iff {Q n e p m : M.obj} (hn : M.mem n M.omega)
    (E : M.Map e n Q) (size : m = M.succ n) :
    TapeCode M M.omega M.empty M.one Q n m e p ↔ BudgetTape M e n Q p := by
  subst m
  constructor
  · rintro ⟨_,P,⟨_,rfl,zero⟩,step⟩
    refine ⟨P,map_at P zero,fun i hi => ?_⟩
    exact step _ _ _ _ _ hi rfl (P.2 i ((M.mem_succ _ _).mpr (.inl hi))).2
      (E.2 i hi).2 (P.2 _ (budget_succ_in_prefix hn hi)).2
  · intro P
    refine ⟨rfl,P.graph,⟨_,rfl,P.initial ▸ (P.graph.2 _ (budget_zero_in_prefix hn)).2⟩,?_⟩
    rintro i _ x y t hi rfl ix iy it
    rw [← map_at P.graph ix,← map_at E iy,← map_at P.graph it]
    exact P.next i hi

def Terminal (M : ZFCModel.{0}) (o z one n p a b : M.obj) : Prop :=
  (n = z ∧ ∃ w, w = M.ordered z one ∧ M.atPair p n w) ∨
  (n ≠ z ∧ ∃ u v w, w = M.ordered u v ∧ M.atPair p n w ∧
    IsRadius M o z u v ∧ Compare M u v a b)

theorem dTerminal (M : ZFCModel.{0}) (o z one n p a b : Nat) :
    M.D (fun s => Terminal M (s o) (s z) (s one) (s n) (s p) (s a) (s b)) := by
  unfold Terminal
  repeat first | apply dCompare | apply dIsRadius | apply D.equal | apply D.orderedEq |
    apply D.atPair | apply D.both | apply D.either | apply D.neg | apply D.some

/-- An actual model-finite witness with common length, two column
products, assigned rational edge cuts, and a checked terminal budget. -/
def PairedBudget (M : ZFCModel.{0}) (o z one Q A mul id L R f g d h B x y a b : M.obj) : Prop :=
  IsRadius M o z a b ∧
  ∃ n l r e p m, M.mem n o ∧ M.Map l n A ∧ M.Map r n A ∧ M.Map e n Q ∧
    RawWordValue M A mul id z l n x ∧ RawWordValue M A mul id z r n y ∧
    AllRows M o z L R f g d h B n l r e ∧ TapeCode M o z one Q n m e p ∧
    Terminal M o z one n p a b

theorem dPairedBudget (M : ZFCModel.{0}) (o z one Q A mul id L R f g d h B x y a b : Nat) :
    M.D (fun s => PairedBudget M (s o) (s z) (s one) (s Q) (s A) (s mul) (s id)
      (s L) (s R) (s f) (s g) (s d) (s h) (s B) (s x) (s y) (s a) (s b)) := by
  unfold PairedBudget
  repeat first | apply dTapeCode | apply dTerminal | apply dIsRadius | apply dRawWordValue |
    apply dAllRows | apply D.graph | apply D.atom | apply D.both | apply D.some

def BudgetOnPairs (M : ZFCModel.{0}) (o z one Q A mul id L R f g d h B k q : M.obj) : Prop :=
  ∃ x y a b, k = M.ordered x y ∧ q = M.ordered a b ∧
    PairedBudget M o z one Q A mul id L R f g d h B x y a b

theorem dBudgetOnPairs (M : ZFCModel.{0}) (o z one Q A mul id L R f g d h B k q : Nat) :
    M.D (fun s => BudgetOnPairs M (s o) (s z) (s one) (s Q) (s A) (s mul) (s id)
      (s L) (s R) (s f) (s g) (s d) (s h) (s B) (s k) (s q)) := by
  unfold BudgetOnPairs
  repeat first | apply dPairedBudget | apply D.orderedEq | apply D.both | apply D.some

/-- Internal graph of exact witnesses, with no assumed metric properties.
The cut readback keeps the same ambient objects and actual radius. -/
theorem paired_budget_graph (U : GroupCode M) (Q L R f g d h B : M.obj)
    (Qprod : M.Product M.omega M.omega Q) :
    ∃ K F, M.Product U.carrier U.carrier K ∧
      M.Rel K Q F (BudgetOnPairs M M.omega M.empty M.one Q U.carrier U.mul U.id L R f g d h B) ∧
      ∀ x y, M.mem x U.carrier → M.mem y U.carrier → ∀ q : Radius M,
        q.small F x y ↔ PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id
          L R f g d h B x y q.num q.den := by
  obtain ⟨K,Kprod⟩ := M.cartesian U.carrier U.carrier
  let arg := push M.omega (push M.empty (push M.one (push Q (push U.carrier (push U.mul
    (push U.id (push L (push R (push f (push g (push d (push h (M.env B)))))))))))))
  obtain ⟨F,HF⟩ := M.relate K Q arg
    (fun s => BudgetOnPairs M (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8)
      (s 9) (s 10) (s 11) (s 12) (s 13) (s 14) (s 15) (s 0) (s 1))
    (dBudgetOnPairs M 5 6 7 8 9 10 11 12 13 14 15 16 17 18 0 1)
  change M.Rel K Q F (BudgetOnPairs M M.omega M.empty M.one Q U.carrier U.mul U.id L R f g d h B) at HF
  refine ⟨K,F,Kprod,HF,fun x y hx hy q => ?_⟩
  have key := (Kprod _).mpr ⟨x,y,hx,hy,rfl⟩
  have rad := (Qprod _).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  refine (HF.2 _ _ key rad).trans ⟨?_,fun h => ⟨_,_,_,_,rfl,rfl,h⟩⟩
  rintro ⟨v,w,a,b,e,j,proof⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj e
  obtain ⟨rfl,rfl⟩ := ordered_inj j
  exact proof

private theorem one_mem (i : M.obj) : M.mem i M.one ↔ i = M.empty :=
  (M.mem_succ _ _).trans
    ⟨fun h => h.elim (fun no => (M.laws.empty_spec _ no).elim) id,Or.inr⟩

private theorem one_graph {A a : M.obj} (ha : M.mem a A) :
    ∃ l, M.Map l M.one A ∧ M.atPair l M.empty a := by
  obtain ⟨l,hl⟩ := M.relate M.one A (M.env a) (fun s => s 1 = s 2) (by sets16410)
  obtain ⟨fm,_⟩ := hl.map (fun _ _ => ⟨a,ha,rfl,fun _ _ e => e⟩)
  exact ⟨l,fm,(hl.2 _ _ ((one_mem _).mpr rfl) ha).mpr rfl⟩

private theorem one_value (U : GroupCode M) {l a : M.obj}
    (L : M.Map l M.one U.carrier) (a0 : M.atPair l M.empty a) :
    RawWordValue M U.carrier U.mul U.id M.empty l M.one a := by
  have oω : M.mem M.one M.omega := M.laws.infinity.1.2 _ M.laws.infinity.1.1
  obtain ⟨p,P⟩ := word_scan_exists U oω L
  have atOne : M.mem M.one (M.succ M.one) := (M.mem_succ _ _).mpr (.inr rfl)
  have prod : M.app p M.one = a := by
    change M.app p (M.succ M.empty) = a
    rw [P.step _ ((one_mem _).mpr rfl),P.start,map_at L a0]
    exact (U.unit_law a (pair_domain L a0).2).1
  exact (raw_word_value U oω L).mpr ⟨p,P,prod ▸ (P.map.2 _ atOne).2⟩

/-- A real pair of internal columns with positive cut codes has a checked
terminal witness at its own budget. For the empty columns, any positive
bound works; here we use the model's 1/1 radius. -/
theorem paired_columns_budget (U : GroupCode M)
    {Q L R f g d h B n l r e : M.obj} (Qprod : M.Product M.omega M.omega Q)
    (hn : M.mem n M.omega) (left : M.Map l n U.carrier) (right : M.Map r n U.carrier)
    (E : M.Map e n Q) (rows : AllRows M M.omega M.empty L R f g d h B n l r e) :
    ∃ (x y : M.obj) (q : Radius M), M.mem x U.carrier ∧ M.mem y U.carrier ∧
      PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id
        L R f g d h B x y q.num q.den := by
  classical
  have pos (i) (hi : M.mem i n) : PositiveCode M M.omega M.empty (M.app e i) := by
    obtain ⟨a,b,eq,pos,_⟩ := rows i _ _ _ hi
      (left.2 i hi).2 (right.2 i hi).2 (E.2 i hi).2
    exact ⟨a,b,eq,pos⟩
  obtain ⟨x,xv,_⟩ := word_value_unique U hn left
  obtain ⟨y,yv,_⟩ := word_value_unique U hn right
  have hx : M.mem x U.carrier := by
    obtain ⟨_,P,hit⟩ := xv
    exact (pair_domain P.map hit).2
  have hy : M.mem y U.carrier := by
    obtain ⟨_,P,hit⟩ := yv
    exact (pair_domain P.map hit).2
  obtain ⟨p,P⟩ := budget_tape_exists hn Qprod E pos
  have endAt : M.atPair p n (M.app p n) :=
    (P.graph.2 _ ((M.mem_succ n n).mpr (.inr rfl))).2
  have criterion (q : Radius M) (last : Terminal M M.omega M.empty M.one n p q.num q.den) :
      PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id L R f g d h B x y q.num q.den :=
    ⟨⟨q.numNat,q.denNat,q.numPos,q.denPos⟩,n,l,r,e,p,M.succ n,hn,left,right,E,
      (raw_word_value U hn left).mpr xv,(raw_word_value U hn right).mpr yv,rows,
      (tape_code_iff hn E rfl).mpr P,last⟩
  by_cases hzero : n = M.empty
  · have on : M.mem M.one M.omega := M.laws.infinity.1.2 _ M.laws.infinity.1.1
    let q : Radius M := ⟨M.one,M.one,on,on,M.succ_ne _,M.succ_ne _⟩
    have hit : M.atPair p n (M.ordered M.empty M.one) := by
      rw [hzero] at endAt ⊢
      exact P.initial ▸ endAt
    exact ⟨x,y,q,hx,hy,criterion q (.inl ⟨hzero,_,rfl,hit⟩)⟩
  · obtain ⟨q,eq⟩ := positive_code_radius (budget_terminal_positive hn hzero P)
    obtain ⟨T,HT⟩ := M.cartesian q.num q.den
    exact ⟨x,y,q,hx,hy,criterion q (.inr
      ⟨hzero,q.num,q.den,_,rfl,eq ▸ endAt,⟨q.numNat,q.denNat,q.numPos,q.denPos⟩,
        T,T,HT,HT,sub_bound (fun _ u => u)⟩)⟩

/-- An actual single-row proof on the fixed two ambient points. Its
terminal code is exactly the input edge radius, without normalization. -/
theorem paired_budget_one_row (U : GroupCode M) {Q L R f g d h B x y : M.obj}
    (Qprod : M.Product M.omega M.omega Q) (hx : M.mem x U.carrier) (hy : M.mem y U.carrier)
    (q : Radius M) (row : PairedRow M M.omega M.empty L R f g d h B x y (M.ordered q.num q.den)) :
    PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id L R f g d h B x y q.num q.den := by
  let c := M.ordered q.num q.den
  have rad := (Qprod c).mpr ⟨q.num,q.den,q.numNat,q.denNat,rfl⟩
  obtain ⟨l,F,l0⟩ := one_graph hx
  obtain ⟨r,G,r0⟩ := one_graph hy
  obtain ⟨e,E,e0⟩ := one_graph rad
  have oω : M.mem M.one M.omega := M.laws.infinity.1.2 _ M.laws.infinity.1.1
  obtain ⟨p,P⟩ := budget_tape_exists oω Qprod E (fun i hi => by
    have z := (one_mem i).mp hi
    subst i
    exact (map_at E e0).symm ▸ positive_code q)
  refine ⟨⟨q.numNat,q.denNat,q.numPos,q.denPos⟩,M.one,l,r,e,p,M.succ M.one,oω,F,G,E,
    one_value U F l0,one_value U G r0,?_,(tape_code_iff oω E rfl).mpr P,?_⟩
  · intro i u v a hi iu iv ia
    have z := (one_mem i).mp hi
    subst i
    have xu := (map_at F iu).symm.trans (map_at F l0)
    have yv := (map_at G iv).symm.trans (map_at G r0)
    have ca := (map_at E ia).symm.trans (map_at E e0)
    subst u v a
    exact row
  · have ep := (budget_tape_one P).trans (map_at E e0)
    have hit : M.atPair p M.one c := ep ▸ (P.graph.2 _ ((M.mem_succ _ _).mpr (.inr rfl))).2
    obtain ⟨T,HT⟩ := M.cartesian q.num q.den
    exact .inr ⟨M.succ_ne M.empty,q.num,q.den,c,rfl,hit,
      ⟨q.numNat,q.denNat,q.numPos,q.denPos⟩,T,T,HT,HT,sub_bound (fun _ a => a)⟩

/-- Old left-factor edges really enter the graph on their actual
ambient images, proved by a one-row table rather than a postulated edge law. -/
theorem paired_budget_left_edge {L U : GroupCode M} {Q R f g d h B x y : M.obj}
    (Qprod : M.Product M.omega M.omega Q) (left : Embedding L U f)
    (hx : M.mem x L.carrier) (hy : M.mem y L.carrier) (q : Radius M) (edge : q.small d x y) :
    PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id
      L.carrier R f g d h B (M.app f x) (M.app f y) q.num q.den :=
  paired_budget_one_row U Qprod (left.1.1.2 x hx).1 (left.1.1.2 y hy).1 q
    ⟨q.num,q.den,rfl,⟨q.numNat,q.denNat,q.numPos,q.denPos⟩,
      .inl ⟨x,y,hx,hy,(left.1.1.2 _ hx).2,(left.1.1.2 _ hy).2,(cut_test_iff _ _ _ _).mpr edge⟩⟩

/-- The symmetric old right-factor input uses the same ambient GroupCode. -/
theorem paired_budget_right_edge {R U : GroupCode M} {Q L f g d h B x y : M.obj}
    (Qprod : M.Product M.omega M.omega Q) (right : Embedding R U g)
    (hx : M.mem x R.carrier) (hy : M.mem y R.carrier) (q : Radius M) (edge : q.small h x y) :
    PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id
      L R.carrier f g d h B (M.app g x) (M.app g y) q.num q.den :=
  paired_budget_one_row U Qprod (right.1.1.2 x hx).1 (right.1.1.2 y hy).1 q
    ⟨q.num,q.den,rfl,⟨q.numNat,q.denNat,q.numPos,q.denPos⟩,
      .inr (.inl ⟨x,y,hx,hy,(right.1.1.2 _ hx).2,(right.1.1.2 _ hy).2,(cut_test_iff _ _ _ _).mpr edge⟩)⟩

/-- Install both actual graphs on the fixed inclusion square.
The mixed graph is not a hypothesis: it is the checked graph obtained
from the actual common-factor metric cuts and compatibility. -/
theorem graphs_from_inclusion_square {C L R U : GroupCode M} {f g p v d h : M.obj}
    (jL : Embedding C L f) (jR : Embedding C R g)
    (iL : Embedding L U p) (iR : Embedding R U v)
    (square : CommonImage C f g p v)
    (DL : MetricCuts L d) (DR : MetricCuts R h) (same : Agrees M C.carrier d h f g) :
    ∃ B Q K F, M.Product M.omega M.omega Q ∧ M.Product U.carrier U.carrier K ∧
      (∀ x y, M.mem x L.carrier → M.mem y R.carrier → ∀ q : Radius M,
        q.small B x y ↔ Witness M C.carrier d h f g x y q) ∧
      (∀ x y, M.mem x U.carrier → M.mem y U.carrier → ∀ q : Radius M,
        q.small F x y ↔ PairedBudget M M.omega M.empty M.one Q U.carrier U.mul U.id
          L.carrier R.carrier p v d h B x y q.num q.den) ∧
      (∀ x y, M.mem x L.carrier → M.mem y L.carrier → ∀ q : Radius M,
        q.small d x y → q.small F (M.app p x) (M.app p y)) ∧
      (∀ x y, M.mem x R.carrier → M.mem y R.carrier → ∀ q : Radius M,
        q.small h x y → q.small F (M.app v x) (M.app v y)) := by
  obtain ⟨B,read,_⟩ := split_mixed_cut_graph jL jR iL iR square DL DR same
  obtain ⟨Q,Qprod⟩ := M.cartesian M.omega M.omega
  obtain ⟨K,F,Kprod,_,exactRead⟩ := paired_budget_graph U Q L.carrier R.carrier p v d h B Qprod
  refine ⟨B,Q,K,F,Qprod,Kprod,read,exactRead,?_,?_⟩
  · intro x y hx hy q edge
    exact (exactRead _ _ (iL.1.1.2 x hx).1 (iL.1.1.2 y hy).1 q).mpr
      (paired_budget_left_edge Qprod iL hx hy q edge)
  · intro x y hx hy q edge
    exact (exactRead _ _ (iR.1.1.2 x hx).1 (iR.1.1.2 y hy).1 q).mpr
      (paired_budget_right_edge Qprod iR hx hy q edge)

end IU16410.DouchaMixed
