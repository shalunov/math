import IUFixedBounded
import IUTrace
import IUOrdinal

/-!
# Borel traces from bounded Separation and internal power sets

All trace values are internal subsets of the internal reals. The input
trees and all their subtrees lie in a transitive cover of the input graph.
Within these two bounds we take the union of all internal partial graphs
obeying the local equations. Countable joins use an internal sequence of
child values as witness, so that each local equation persists in the union.
-/

set_option autoImplicit false
noncomputable section

namespace IU1082.Conventional

open IUActualGroundForcing IUActualGroundForcing.Membership ZFSet
open IU1082.Square
open InvariantsUniversality.JPCube (Cantor)
open scoped Classical

namespace Traces

local infix:50 " ∊ₘ " => member
local infix:50 " ≐ₘ " => equal
local infixr:35 " ∧ₘ " => both
local infixr:30 " ∨ₘ " => either
local infixr:25 " ⟹ₘ " => implies
local infix:20 " ⟺ₘ " => equiv

variable {W : ZFSet.{0}} (B : BoundedOps W)

private theorem index {i : ZFSet.{0}} (hi : i ∈ ZFSet.omega) : ∃ n, nat n = i := by
  rw [omega_eq_nat_range] at hi
  exact ZFSet.mem_range.mp hi

private theorem right_mem {D x y : ZFSet.{0}} (tr : D.IsTransitive) (h : pair x y ∈ D) :
    y ∈ D :=
  tr.mem_trans (mem_pair.mpr (.inr rfl)) (tr.mem_trans (mem_pair.mpr (.inr rfl)) h)

private theorem right_bound {x y D : ZFSet.{0}} (h : pair x y ∈ D) :
    y ∈ sUnion (sUnion D) :=
  mem_sUnion.mpr ⟨{x,y},mem_sUnion.mpr ⟨_,h,mem_pair.mpr (.inr rfl)⟩,
    mem_pair.mpr (.inr rfl)⟩

private theorem pair_not_nat (x y : ZFSet.{0}) : pair x y ∉ ZFSet.omega := by
  intro hi
  obtain ⟨n,hn⟩ := index hi
  cases n with
  | zero =>
    have hm : ({x} : ZFSet) ∈ nat 0 := hn.symm ▸ (mem_insert _ _ : ({x} : ZFSet) ∈ pair x y)
    simp [nat] at hm
  | succ n =>
    have hm : (∅ : ZFSet) ∈ nat (n+1) := by
      rw [← Ordinal.toZFSet_zero, nat, Ordinal.toZFSet_mem_toZFSet_iff]
      simp
    rw [hn, ZFSet.pair, mem_insert_iff, mem_singleton] at hm
    rcases hm with eq | eq
    · exact notMem_empty x (eq.symm ▸ mem_singleton.mpr rfl)
    · exact notMem_empty x (eq.symm ▸ mem_insert x {y})

private theorem real_sub (x : Cantor) : real x ⊆ ZFSet.omega := by
  intro i hi
  obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hi
  exact nat_omega n.val

private theorem real_eq {a : ZFSet.{0}} (ha : a ⊆ ZFSet.omega) (x : Cantor)
    (spec : ∀ n, nat n ∈ a ↔ x n = true) : a = real x := by
  apply ZFSet.ext
  intro i
  by_cases hi : i ∈ ZFSet.omega
  · obtain ⟨n,rfl⟩ := index hi
    exact (spec n).trans (mem_real x n).symm
  · exact ⟨fun h => (hi (ha h)).elim,fun h => (hi (real_sub x h)).elim⟩

private theorem reals_iff {a : ZFSet.{0}} :
    a ∈ reals W ↔ a ∈ W ∧ a ⊆ ZFSet.omega := by
  constructor
  · intro ha
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp ha
    exact ⟨x.property,real_sub x.val⟩
  · rintro ⟨ha,sub⟩
    let x : Cantor := fun n => decide (nat n ∈ a)
    have eq : a = real x := real_eq sub x fun n => (decide_eq_true_iff).symm
    exact ZFSet.mem_range.mpr ⟨⟨x,eq ▸ ha⟩,eq.symm⟩

include B in
theorem reals_mem : reals W ∈ W := by
  obtain ⟨Y,hY,pow⟩ := B.power _ B.infinity
  suffices reals W = Y by rwa [this]
  refine ZFSet.ext fun a => ?_
  rw [reals_iff]
  exact ⟨fun h => (pow _ h.1).mpr h.2,fun ha =>
    ⟨B.transitive.mem_trans ha hY,(pow _ (B.transitive.mem_trans ha hY)).mp ha⟩⟩

private def readF (U G a i : Tm) : Fm :=
  Eb U fun v => pack i v ∊ₘ G ∧ₘ a ∊ₘ v

private def Read (u : ℕ → ZFSet.{0}) (a i : ZFSet.{0}) : Prop :=
  ∃ v ∈ sUnion (sUnion (graph u)), pair i v ∈ graph u ∧ a ∈ v

private theorem read_iff (u : ℕ → ZFSet.{0}) (a : ZFSet.{0}) (n : ℕ) :
    Read u a (nat n) ↔ a ∈ u n := by
  constructor
  · rintro ⟨v,_,hv,hm⟩
    rwa [(mem_graph _ n _).mp hv]
  · intro hm
    have hp : pair (nat n) (u n) ∈ graph u := (mem_graph _ n _).mpr rfl
    exact ⟨_,right_bound hp,hp,hm⟩

include B in
private theorem sectionAt (u : ℕ → ZFSet.{0}) (hu : graph u ∈ W) (a : ZFSet.{0}) (ha : a ∈ W) :
    real (fun n => decide (a ∈ u n)) ∈ W := by
  have hU := B.sUnion (B.sUnion hu)
  have h := B.transfer (readF (bound 0) (bound 1) (bound 2) (bound 3) 4) (by decide)
    [a,graph u,sUnion (sUnion (graph u))]
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl | rfl | rfl) <;> assumption)
    B.infinity (Read u a) (fun _ _ => Iff.rfl)
  have sub : ZFSet.sep (Read u a) ZFSet.omega ⊆ ZFSet.omega := fun _ hi => (mem_sep.mp hi).1
  have eq := real_eq sub (fun n => decide (a ∈ u n)) (by
    intro n
    rw [mem_sep,and_iff_right (nat_omega n),read_iff,decide_eq_true_iff])
  rwa [← eq]

private def sectionF (w R U G e : Tm) : Fm :=
  Eb R fun a => Eb R fun b => e ≐ₘ pack a b ∧ₘ Ab w fun i => i ∊ₘ b ⟺ₘ readF U G a i

include B in
private theorem sections (u : ℕ → ZFSet.{0}) (hu : graph u ∈ W) :
    restricted W (fun x n => decide (real x ∈ u n)) ∈ W := by
  have hR := reals_mem B
  have hU := B.sUnion (B.sUnion hu)
  have hw := B.infinity
  let test := fun e => ∃ a ∈ reals W, ∃ b ∈ reals W, e = pair a b ∧
    ∀ i ∈ ZFSet.omega, i ∈ b ↔ Read u a i
  have h := B.transfer (sectionF (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5)
    (by decide) [graph u,sUnion (sUnion (graph u)),reals W,ZFSet.omega]
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl | rfl | rfl | rfl) <;> assumption)
    (B.prod hR hR) test (fun _ _ => Iff.rfl)
  suffices restricted W (fun x n => decide (real x ∈ u n)) =
      ZFSet.sep test (prod (reals W) (reals W)) by rwa [this]
  apply ZFSet.ext
  intro e
  rw [restricted, ZFSet.mem_range, mem_sep]
  constructor
  · rintro ⟨x,rfl⟩
    have hb := reals_iff.mpr ⟨sectionAt B u hu _ x.property,real_sub _⟩
    refine ⟨pair_mem_prod.mpr ⟨mem_reals x,hb⟩,_,mem_reals x,_,hb,rfl,?_⟩
    intro i hi
    obtain ⟨n,rfl⟩ := index hi
    rw [mem_real,read_iff,decide_eq_true_iff]
  · rintro ⟨_,a,ha,b,hb,rfl,spec⟩
    obtain ⟨x,rfl⟩ := ZFSet.mem_range.mp ha
    refine ⟨x,congrArg (pair _) (real_eq (reals_iff.mp hb).2 _ ?_).symm⟩
    intro n
    rw [spec _ (nat_omega n),read_iff,decide_eq_true_iff]

private def unionF (w Y G a : Tm) : Fm :=
  Eb w fun i => Eb Y fun v => pack i v ∊ₘ G ∧ₘ a ∊ₘ v

private def joinF (w D Y R F g G y : Tm) : Fm :=
  (Ab w fun i => Eb D fun t => Eb Y fun v =>
    pack i t ∊ₘ g ∧ₘ pack t v ∊ₘ F ∧ₘ pack i v ∊ₘ G ∧ₘ
    Ab Y fun z => pack i z ∊ₘ G ⟹ₘ z ≐ₘ v) ∧ₘ
  Ab R fun a => a ∊ₘ y ⟺ₘ unionF w Y G a

private def validF (w zero one R D Y T F : Tm) : Fm :=
  Ab F fun e => Eb D fun x => Eb Y fun y => e ≐ₘ pack x y ∧ₘ
    ((x ∊ₘ w ∧ₘ Ab R fun a => a ∊ₘ y ⟺ₘ x ∊ₘ a) ∨ₘ
     (Eb D fun t => Eb Y fun v => x ≐ₘ pack zero t ∧ₘ pack t v ∊ₘ F ∧ₘ
       Ab R fun a => a ∊ₘ y ⟺ₘ negation (a ∊ₘ v)) ∨ₘ
     Eb D fun g => Eb T fun G => x ≐ₘ pack one g ∧ₘ joinF w D Y R F g G y)

private def validFormula : Formula :=
  validF (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) (bound 6) (bound 7) 8

/-- D bounds the subcodes, Y the outputs, T the sequences of join outputs,
and Q the partial graphs. The three powers are all relative to W. -/
private structure Bounds (W : ZFSet.{0}) where
  ops : BoundedOps W
  D : ZFSet.{0}
  Y : ZFSet.{0}
  T : ZFSet.{0}
  Q : ZFSet.{0}
  hD : D ∈ W
  hY : Y ∈ W
  hT : T ∈ W
  hQ : Q ∈ W
  tr : D.IsTransitive
  values : ∀ y ∈ W, y ∈ Y ↔ y ⊆ reals W
  rows : ∀ G ∈ W, G ∈ T ↔ G ⊆ prod ZFSet.omega Y
  graphs : ∀ F ∈ W, F ∈ Q ↔ F ⊆ prod D Y

namespace Bounds

variable (A : Bounds W) {F K x y : ZFSet.{0}}

private def UnionTest (G a : ZFSet.{0}) : Prop :=
  ∃ i ∈ ZFSet.omega, ∃ v ∈ A.Y, pair i v ∈ G ∧ a ∈ v

private def Join (F g G y : ZFSet.{0}) : Prop :=
  (∀ i ∈ ZFSet.omega, ∃ t ∈ A.D, ∃ v ∈ A.Y,
    pair i t ∈ g ∧ pair t v ∈ F ∧ pair i v ∈ G ∧ ∀ z ∈ A.Y, pair i z ∈ G → z = v) ∧
  ∀ a ∈ reals W, a ∈ y ↔ A.UnionTest G a

private def Step (F x y : ZFSet.{0}) : Prop :=
  (x ∈ ZFSet.omega ∧ ∀ a ∈ reals W, a ∈ y ↔ x ∈ a) ∨
  (∃ t ∈ A.D, ∃ v ∈ A.Y, x = pair (nat 0) t ∧ pair t v ∈ F ∧
    ∀ a ∈ reals W, a ∈ y ↔ a ∉ v) ∨
  ∃ g ∈ A.D, ∃ G ∈ A.T, x = pair (nat 1) g ∧ A.Join F g G y

private def Valid (F : ZFSet.{0}) : Prop :=
  ∀ e ∈ F, ∃ x ∈ A.D, ∃ y ∈ A.Y, e = pair x y ∧ A.Step F x y

private def full : ZFSet.{0} := sUnion (ZFSet.sep A.Valid A.Q)

private theorem full_mem : A.full ∈ W := by
  have hw := A.ops.infinity
  have h0 := A.ops.transitive.mem_trans (nat_omega 0) hw
  have h1 := A.ops.transitive.mem_trans (nat_omega 1) hw
  exact A.ops.sUnion (A.ops.transfer validFormula (by decide)
    [A.T,A.Y,A.D,reals W,nat 1,nat 0,ZFSet.omega]
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
        · exact A.hT
        · exact A.hY
        · exact A.hD
        · exact reals_mem A.ops
        all_goals assumption)
    A.hQ A.Valid (fun _ _ => Iff.rfl))

private theorem sub {v} (hv : v ∈ A.Y) : v ⊆ reals W :=
  (A.values _ (A.ops.transitive.mem_trans hv A.hY)).mp hv

private theorem step_mono (s : A.Step F x y) (subF : F ⊆ K) : A.Step K x y := by
  rcases s with a | ⟨t,ht,v,hv,eq,he,h⟩ | ⟨g,hg,G,hG,eq,j,h⟩
  · exact .inl a
  · exact .inr (.inl ⟨t,ht,v,hv,eq,subF he,h⟩)
  · refine .inr (.inr ⟨g,hg,G,hG,eq,?_,h⟩)
    intro i hi
    obtain ⟨t,ht,v,hv,hg,hf,hG,hu⟩ := j i hi
    exact ⟨t,ht,v,hv,hg,subF hf,hG,hu⟩

private theorem valid : A.Valid A.full := by
  intro e he
  obtain ⟨F,hF,h⟩ := mem_sUnion.mp he
  obtain ⟨x,hx,y,hy,eq,s⟩ := (mem_sep.mp hF).2 _ h
  exact ⟨x,hx,y,hy,eq,A.step_mono s (fun _ hf => mem_sUnion.mpr ⟨F,hF,hf⟩)⟩

private theorem entry (h : pair x y ∈ A.full) : x ∈ A.D ∧ y ∈ A.Y ∧ A.Step A.full x y := by
  obtain ⟨a,ha,b,hb,eq,s⟩ := A.valid _ h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  exact ⟨ha,hb,s⟩

/-- Adjoining a node whose child equations are already witnessed yields
another internal partial graph, hence its entry belongs to the union. -/
private theorem add (hx : x ∈ A.D) (hy : y ∈ A.Y) (s : A.Step A.full x y) :
    pair x y ∈ A.full := by
  let H := ({pair x y} : ZFSet) ∪ A.full
  have subF : A.full ⊆ H := fun _ he => mem_union.mpr (.inr he)
  have hH : H ∈ W := A.ops.toGroundBase.union
    (A.ops.toGroundBase.singleton (A.ops.toGroundBase.pair (A.ops.transitive.mem_trans hx A.hD)
      (A.ops.transitive.mem_trans hy A.hY))) A.full_mem
  have good : A.Valid H := by
    intro e he
    rcases mem_union.mp he with hr | hf
    · exact ⟨x,hx,y,hy,mem_singleton.mp hr,A.step_mono s subF⟩
    obtain ⟨a,ha,b,hb,eq,t⟩ := A.valid _ hf
    exact ⟨a,ha,b,hb,eq,A.step_mono t subF⟩
  have bound : H ⊆ prod A.D A.Y := by
    intro e he
    obtain ⟨a,ha,b,hb,rfl,_⟩ := good _ he
    exact pair_mem_prod.mpr ⟨ha,hb⟩
  exact mem_sUnion.mpr ⟨H,mem_sep.mpr ⟨(A.graphs _ hH).mpr bound,good⟩,
    mem_union.mpr (.inl (mem_singleton.mpr rfl))⟩

private theorem sep_eq (hy : y ∈ A.Y) (p : ZFSet.{0} → Prop)
    (h : ∀ a ∈ reals W, a ∈ y ↔ p a) : y = ZFSet.sep p (reals W) := by
  apply ZFSet.ext
  intro a
  rw [mem_sep]
  exact ⟨fun ha => ⟨A.sub hy ha,(h a (A.sub hy ha)).mp ha⟩,
    fun ha => (h a ha.1).mpr ha.2⟩

private theorem joined {g G : ZFSet.{0}} (hy : y ∈ A.Y) (j : A.Join A.full g G y) :
    ∃ u : ℕ → ZFSet.{0}, (∀ n, ∃ t, pair (nat n) t ∈ g ∧ pair t (u n) ∈ A.full) ∧
      y = sUnion (ZFSet.range u) := by
  choose t _ u hu hg hf hG unique using fun i => j.1 _ (nat_omega i)
  refine ⟨u,fun i => ⟨t i,hg i,hf i⟩,ZFSet.ext fun a => ?_⟩
  rw [mem_sUnion]
  constructor
  · intro ha
    obtain ⟨i,hi,v,hv,hiv,hm⟩ := (j.2 a (A.sub hy ha)).mp ha
    obtain ⟨n,rfl⟩ := index hi
    exact ⟨v,ZFSet.mem_range.mpr ⟨n,(unique n v hv hiv).symm⟩,hm⟩
  · rintro ⟨v,hv,ha⟩
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hv
    exact (j.2 a (A.sub (hu n) ha)).mpr ⟨_,nat_omega n,_,hu n,hG n,ha⟩

private theorem equations : TraceGraph W A.full := by
  constructor
  · intro n y h
    obtain ⟨_,hy,s⟩ := A.entry h
    rcases s with ⟨_,t⟩ | ⟨_,_,_,_,eq,_⟩ | ⟨_,_,_,_,eq,_⟩
    · exact A.sep_eq hy _ t
    · exact (pair_not_nat _ _ (eq ▸ nat_omega n)).elim
    · exact (pair_not_nat _ _ (eq ▸ nat_omega n)).elim
  · intro t y h
    obtain ⟨_,hy,s⟩ := A.entry h
    rcases s with a | ⟨b,_,v,_,eq,hv,r⟩ | ⟨_,_,_,_,eq,_⟩
    · exact (pair_not_nat _ _ a.1).elim
    · obtain rfl := (pair_inj.mp eq).2
      exact ⟨v,hv,A.sep_eq hy _ r⟩
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp eq).1)).elim
  · intro g y h
    obtain ⟨_,hy,s⟩ := A.entry h
    rcases s with a | ⟨_,_,_,_,eq,_⟩ | ⟨b,_,G,_,eq,j⟩
    · exact (pair_not_nat _ _ a.1).elim
    · exact (Nat.zero_ne_one (nat_injective (pair_inj.mp eq).1.symm)).elim
    · obtain rfl := (pair_inj.mp eq).2
      exact A.joined hy j

private abbrev codes (c : ℕ → Code) := graph fun n => (c n).raw
private abbrev outputs (W : ZFSet.{0}) (c : ℕ → Code) := graph fun n => trace W (c n)

private def rowF (w D Y g F e : Tm) : Fm :=
  Eb w fun i => Eb D fun t => Eb Y fun v =>
    e ≐ₘ pack i v ∧ₘ pack i t ∊ₘ g ∧ₘ pack t v ∊ₘ F

private theorem child {c : ℕ → Code} (hc : codes c ∈ A.D) (n : ℕ) : (c n).raw ∈ A.D :=
  right_mem A.tr (A.tr.mem_trans ((mem_graph _ n _).mpr rfl) hc)

private theorem output_mem {c : ℕ → Code} (hc : codes c ∈ A.D)
    (he : ∀ n, pair (c n).raw (trace W (c n)) ∈ A.full) :
    outputs W c ∈ W ∧ outputs W c ∈ A.T := by
  have hw := A.ops.infinity
  have hg := A.ops.transitive.mem_trans hc A.hD
  have ht (n : ℕ) := (A.entry (he n)).2.1
  have subG : outputs W c ⊆ prod ZFSet.omega A.Y := by
    intro e h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    exact pair_mem_prod.mpr ⟨nat_omega i,ht i⟩
  suffices hG : outputs W c ∈ W from ⟨hG,(A.rows _ hG).mpr subG⟩
  let R := fun e => ∃ i ∈ ZFSet.omega, ∃ t ∈ A.D, ∃ v ∈ A.Y,
    e = pair i v ∧ pair i t ∈ codes c ∧ pair t v ∈ A.full
  have hR := A.ops.transfer
    (rowF (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) 6)
    (by decide) [A.full,codes c,A.Y,A.D,ZFSet.omega]
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl | rfl | rfl | rfl | rfl)
        · exact A.full_mem
        · exact hg
        · exact A.hY
        · exact A.hD
        · exact hw)
    (A.ops.prod hw A.hY) R (fun _ _ => Iff.rfl)
  suffices outputs W c = ZFSet.sep R (prod ZFSet.omega A.Y) by rwa [this]
  apply ZFSet.ext
  intro e
  rw [mem_sep]
  constructor
  · intro h
    refine ⟨subG h,?_⟩
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨_,nat_omega n,_,A.child hc n,_,ht n,rfl,(mem_graph _ n _).mpr rfl,he n⟩
  · rintro ⟨_,i,hi,t,_,v,_,rfl,hc',hv⟩
    obtain ⟨n,rfl⟩ := index hi
    obtain rfl := (mem_graph _ n _).mp hc'
    exact (mem_graph _ n _).mpr (A.equations.agree (c n) v hv).symm

private theorem union_mem {u : ℕ → ZFSet.{0}} (hu : graph u ∈ W) (hv : ∀ i, u i ∈ A.Y) :
    sUnion (ZFSet.range u) ∈ A.Y ∧
    ∀ a ∈ reals W, a ∈ sUnion (ZFSet.range u) ↔ A.UnionTest (graph u) a := by
  have subU : sUnion (ZFSet.range u) ⊆ reals W := by
    intro a ha
    obtain ⟨v,hv',h⟩ := mem_sUnion.mp ha
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hv'
    exact A.sub (hv n) h
  have spec (a : ZFSet.{0}) : a ∈ sUnion (ZFSet.range u) ↔ A.UnionTest (graph u) a := by
    rw [mem_sUnion]
    constructor
    · rintro ⟨v,hv',ha⟩
      obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hv'
      exact ⟨_,nat_omega n,_,hv n,(mem_graph _ n _).mpr rfl,ha⟩
    · rintro ⟨i,hi,v,_,hp,ha⟩
      obtain ⟨n,rfl⟩ := index hi
      exact ⟨v,ZFSet.mem_range.mpr ⟨n,(mem_graph _ n _).mp hp⟩,ha⟩
  refine ⟨?_,fun a _ => spec a⟩
  have hm := A.ops.transfer (unionF (bound 0) (bound 1) (bound 2) (bound 3) 4)
    (by decide) [graph u,A.Y,ZFSet.omega]
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]
        rintro _ (rfl | rfl | rfl)
        · exact hu
        · exact A.hY
        · exact A.ops.infinity)
    (reals_mem A.ops) (A.UnionTest (graph u)) (fun _ _ => Iff.rfl)
  have eq : sUnion (ZFSet.range u) = ZFSet.sep (A.UnionTest (graph u)) (reals W) :=
    ZFSet.ext fun a => by
      rw [mem_sep]
      exact ⟨fun ha => ⟨subU ha,(spec a).mp ha⟩,fun h => (spec a).mpr h.2⟩
  rw [← eq] at hm
  exact (A.values _ hm).mpr subU

private theorem compute (c : Code) (hc : c.raw ∈ A.D) :
    pair c.raw (trace W c) ∈ A.full := by
  induction c with
  | bit n =>
    have hi := A.ops.transitive.mem_trans (nat_omega n) A.ops.infinity
    have hy := A.ops.transfer (.mem (.var 1) (.var 0)) (by decide) [nat n]
      (by simpa using hi) (reals_mem A.ops) (fun z => nat n ∈ z) (fun _ _ => Iff.rfl)
    rw [trace]
    refine A.add hc ((A.values _ hy).mpr (fun _ h => (mem_sep.mp h).1)) (.inl ⟨nat_omega n,?_⟩)
    exact fun _ ha => mem_sep.trans (and_iff_right ha)
  | neg c ih =>
    have ht : c.raw ∈ A.D := right_mem A.tr hc
    have he := ih ht
    have hv := (A.entry he).2.1
    have hm := A.ops.transitive.mem_trans hv A.hY
    have hy := A.ops.transfer (.neg (.mem (.var 0) (.var 1))) (by decide) [trace W c]
      (by simpa using hm) (reals_mem A.ops) (fun z => z ∉ trace W c) (fun _ _ => Iff.rfl)
    rw [trace]
    refine A.add hc ((A.values _ hy).mpr (fun _ h => (mem_sep.mp h).1))
      (.inr (.inl ⟨_,ht,_,hv,rfl,he,?_⟩))
    exact fun _ ha => mem_sep.trans (and_iff_right ha)
  | join c ih =>
    have hg : codes c ∈ A.D := right_mem A.tr hc
    have he (i : ℕ) := ih i (A.child hg i)
    have hv (i : ℕ) := (A.entry (he i)).2.1
    obtain ⟨hG,hr⟩ := A.output_mem hg he
    obtain ⟨hy,hs⟩ := A.union_mem hG hv
    rw [trace]
    refine A.add hc hy (.inr (.inr ⟨_,hg,_,hr,rfl,?_,hs⟩))
    intro i hi
    obtain ⟨n,rfl⟩ := index hi
    exact ⟨_,A.child hg n,_,hv n,(mem_graph _ n _).mpr rfl,he n,
      (mem_graph _ n _).mpr rfl,fun z _ hz => ((mem_graph _ n z).mp hz).symm⟩

end Bounds

end Traces

open Traces

/-- The only cover required is for the input graph of raw codes. -/
theorem traces_of_bounded {W : ZFSet.{0}} (B : BoundedOps W)
    (tc : ∀ a ∈ W, ∃ d ∈ W, a ∈ d ∧ d.IsTransitive) : TraceFragment W := by
  refine ⟨?_,sectionAt B,sections B⟩
  intro c hc
  obtain ⟨D,hD,hcD,tr⟩ := tc _ hc
  obtain ⟨Y,hY,values⟩ := B.power _ (reals_mem B)
  obtain ⟨T,hT,rows⟩ := B.power _ (B.prod B.infinity hY)
  obtain ⟨Q,hQ,graphs⟩ := B.power _ (B.prod hD hY)
  let A : Bounds W := ⟨B,D,Y,T,Q,hD,hY,hT,hQ,tr,values,rows,graphs⟩
  have he (n : ℕ) := A.compute (c n) (A.child (c := c) hcD n)
  exact ⟨A.full,A.full_mem,A.equations,fun n => trace W (c n),
    (A.output_mem hcD he).1,he⟩

end IU1082.Conventional
