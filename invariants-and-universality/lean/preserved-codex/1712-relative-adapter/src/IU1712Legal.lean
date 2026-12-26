import IU1712Padding
/-! From accepted matrices to legal internal graphs. A finite core is
impossible even at a nonprime point. Only the port choices for the
singular cap require additional ground sets. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 2200000
noncomputable section
universe u
namespace IU1712.Code
open IUActualGroundForcing MixedBV.Ground ZFSet
open Cardinal Order EastonGround EastonBV SparseSpectrum MixedBV
open scoped Classical
variable {P : Type u} [Preorder P] {S : Stage P} {G : Set S.forcing.Conditions}
  {r v : Cardinal.{u}} {m : Arrow} {l : Levels r}
local notation "B" => PosetRO P
local notation "V" => DeltaCount.Stage r
local notation "Mtx" => BooleanSimpleGraph B V
local notation "L" => ord r.ord
local notation "tag" => atOrd r.ord
local notation "N" => extension S.forcing G

variable (hG : Generic S.forcing G)
variable {A : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage r)}
  {D : ZFSet.{u}}

theorem traceShape (A : Mtx) : Shape L (traceSet hG r A.bit) := by
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨⟨⟨x,y⟩,_⟩,rfl⟩ := ZFSet.mem_range.mp he
    exact ⟨_,listed _ x,_,listed _ y,rfl⟩
  intro x _ y _ e
  obtain ⟨i,j,rfl,rfl,b⟩ := (traceSet_pair hG).mp e
  constructor
  · intro eq
    obtain rfl := listed_inj _ eq
    exact (S.generic hG).point.proper ((S.generic hG).point.up (A.loopless _).le b)
  · exact (traceSet_trace hG _ j i).mpr ((S.generic hG).point.up (A.symm i j).le b)

theorem von_finite (n : ℕ) : Set.Finite (von.{u} n : Set ZFSet) := by
  induction n with
  | zero =>
    have e : (von.{u} 0 : Set ZFSet) = ∅ := Set.eq_empty_of_forall_notMem notMem_empty
    rw [e]
    exact Set.finite_empty
  | succ n ih =>
    exact (ih.insert (von n)).subset fun _ h => mem_insert_iff.mp (by rwa [← von_succ])

theorem finite_indices (B₀ : FiniteFrame N) (hl : L ∈ N) {X : ZFSet.{u}} {n : ℕ}
    (small : Into N X (von n)) : Set.Finite {i : V | tag i ∈ X} := by
  obtain ⟨R,_,k,h⟩ := small
  let I := {i : V // tag i ∈ X}
  choose f v p using fun i : I => h _ i.property
  have : Finite ↥(von.{u} n) := (von_finite n).to_subtype
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun i : I => (⟨f i,v i⟩ : ↥(von n)))
  intro i j eq
  exact Subtype.ext (listed_inj _ ((k _ (B₀.down hl (listed _ i.val))
    _ (B₀.down (B₀.nat _) (v i)) _ (B₀.down hl (listed _ j.val))
    _ (B₀.down (B₀.nat _) (v j)) (p i) (p j)).mpr (congrArg Subtype.val eq)))

theorem finite_meet (W : Internal.Point P) {I : Type u} (T : Finset I) (f : I → B)
    (all : ∀ i ∈ T, W.sees (f i)) :
    ∃ a, W.sees a ∧ ∀ i ∈ T, a ≤ f i := by
  induction T using Finset.induction_on with
  | empty => exact ⟨_,W.top,fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert x t _ ih =>
    obtain ⟨a,ha,k⟩ := ih fun i hi => all _ (Finset.mem_insert_of_mem hi)
    refine ⟨_,W.meet (all x (Finset.mem_insert_self _ _)) ha,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact inf_le_left
    · exact inf_le_right.trans (k _ h)

theorem traceLeaves (B₀ : FiniteFrame N) (hl : L ∈ N)
    (tr : Trace hG r A.bit D) (ac : Wood.Acyclic A ⊤) : Leaves N omega L D := by
  rintro X _ sub ⟨n,hn,into⟩ ⟨w,hw,_⟩
  obtain ⟨k,rfl⟩ := omega_cases hn
  have h := finite_indices B₀ hl into
  let T := h.toFinset
  have ht (i : V) : i ∈ T ↔ tag i ∈ X := h.mem_toFinset
  obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp (sub _ hw)
  have ne : T.Nonempty := ⟨i,(ht i).mpr hw⟩
  by_contra none
  push Not at none
  have two (x : V) (hx : x ∈ T) :
      ∃ y z : V, y ∈ T ∧ z ∈ T ∧ y ≠ z ∧ (S.generic hG).point.sees (A.bit x y ⊓ A.bit x z) := by
    obtain ⟨y,hy,z,hz,e,f,k'⟩ := none _ ((ht _).mp hx)
    obtain ⟨a,rfl⟩ := (Stage.ordinal_elements _ _).mp (sub _ hy)
    obtain ⟨b,rfl⟩ := (Stage.ordinal_elements _ _).mp (sub _ hz)
    exact ⟨a,b,(ht a).mpr hy,(ht b).mpr hz,fun t => k' (congrArg (atOrd r.ord) t),
      (S.generic hG).point.meet ((tr _ _).mp e) ((tr _ _).mp f)⟩
  have : Nonempty V := ⟨i⟩
  choose! y z yT zT yz e using two
  obtain ⟨a,ha,ok⟩ := finite_meet (S.generic hG).point T
    (fun x => A.bit x (y x) ⊓ A.bit x (z x)) e
  exact (S.generic hG).point.proper ((S.generic hG).point.up (Wood.Orientation.no_core ac ne fun x hx =>
    ⟨_,yT x hx,_,zT x hx,yz x hx,(ok x hx).trans inf_le_left,(ok x hx).trans inf_le_right⟩) ha)


structure Port (A : Mtx) (x : V) (p : P) where
  q : P
  sub : q ≤ p
  k : Cardinal.{u}
  small : k < r
  row : k.ord.ToType → V → B
  one : ∀ i y z, y ≠ z → Disjoint (row i y) (row i z)
  all : ∀ y, condition q ⊓ A.bit x y ≤ ⨆ i, row i y

theorem ports (a : Accepted l m A) (x : V) (p : P) : Nonempty (Port A x p) := by
  have c : Capped l A := by
    cases m
    · exact a
    · exact a
    · exact a.1
  obtain ⟨q,le,k,b,f,u,w⟩ := (capped_iff l A).mp c x p
  exact ⟨q,le,k,b,f,u,w⟩

variable {x : DeltaCount.Stage r} {p : P}

def live (w : Port A x p) := {y : V // ∃ i, (S.generic hG).point.sees (w.row i y)}

def first (w : Port A x p) (y : live hG w) : w.k.ord.ToType :=
  wellFounded_lt.min (fun i => (S.generic hG).point.sees (w.row i y.val)) y.property

theorem first_hit (w : Port A x p) (y : live hG w) :
    (S.generic hG).point.sees (w.row (first hG w y) y.val) := wellFounded_lt.prop_min y.property

def portCode (w : Port A x p) : ZFSet.{u} :=
  ZFSet.range fun y : live hG w => ZFSet.pair (tag y.val) (atOrd w.k.ord (first hG w y))

theorem portMatch (w : Port A x p) : Match N (portCode hG w) := by
  intro a _ b _ c _ d _ ab cd
  obtain ⟨y,e⟩ := ZFSet.mem_range.mp ab
  obtain ⟨z,f⟩ := ZFSet.mem_range.mp cd
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp e
  obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp f
  constructor
  · intro eq
    obtain rfl : y = z := Subtype.ext (listed_inj _ eq)
    rfl
  · intro eq
    have i := listed_inj _ eq
    have h := first_hit hG w y
    rw [i] at h
    by_contra ne
    have yz : y.val ≠ z.val := fun e => ne (congrArg (atOrd r.ord) e)
    exact (S.generic hG).point.proper ((S.generic hG).point.up (disjoint_iff.mp (w.one _ _ _ yz)).le
      ((S.generic hG).point.meet h (first_hit hG w z)))

/-- Capped gives the port data without any new hypotheses. This
condition asks for codes of the selected refinements, the row-decision
sets and the graph of the least active port. -/
def PortCodes (A : Mtx) : Prop :=
  ∀ x, ∃ w : ∀ p, Port A x p,
    S.groundSet (Set.range fun p => (w p).q) ∈ S.M ∧
    ∀ p, S.iso (w p).q ∈ G →
      portCode hG (w p) ∈ N ∧ ∀ y, Split S (fun i => (w p).row i y)

theorem traceCap (tr : Trace hG r A.bit D) (s : PortCodes hG A) : Cap N L L D := by
  intro z hz
  obtain ⟨i,rfl⟩ := (Stage.ordinal_elements _ _).mp hz
  obtain ⟨w,code,t⟩ := s i
  obtain ⟨p,hp⟩ := hitRange hG _ (fun p => (w p).sub) code
  have k : ord (w p).k.ord ∈ L := ZFSet.mk_mem_iff.mpr
    (ordPreset_mem_of_lt (Cardinal.ord_lt_ord.mpr (w p).small))
  refine ⟨_,k,_,(t p hp).1,portMatch hG (w p),?_⟩
  intro y hy edge
  obtain ⟨j,rfl⟩ := (Stage.ordinal_elements _ _).mp hy
  have u := pick hG ((t p hp).2 j) ((S.generic hG).point.up ((w p).all j)
    ((S.generic hG).point.meet (show (S.generic hG).point.sees (condition (w p).q) from ⟨_,hp,le_rfl⟩) ((tr i j).mp edge)))
  let a : live hG (w p) := ⟨j,u⟩
  exact ⟨_,listed _ (first hG (w p) a),ZFSet.mem_range_self a⟩

theorem traceLegal (B₀ : FiniteFrame N) (hl : L ∈ N)
    (a : Accepted l m A) (stock : PortCodes hG A) :
    Legal m N omega L L (traceSet hG r A.bit) := by
  have t := traceSet_trace hG A.bit
  refine ⟨traceShape hG _,traceCap hG t stock,?_⟩
  cases m
  · rfl
  · rfl
  · exact traceLeaves hG B₀ hl t a.2

end IU1712.Code
end
