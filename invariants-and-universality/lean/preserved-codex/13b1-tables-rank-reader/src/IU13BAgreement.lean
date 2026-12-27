import IU13BHeight
import IU13BNames

/-! §13.B.1, line 3472. Agreement above every countable ordinal.
The pair sequence is a single actual set in the same ground as the
assignment forcing. This result does not require a countable ground. -/
noncomputable section
namespace IU13B.Height
open Set

theorem cofinal_large {s : Set Index} (h : ∀ a, ∃ b ∈ s, a < b) : ¬s.Countable := by
  intro hc
  apply large
  apply (hc.biUnion fun i _ => initial i).mono
  intro a _
  obtain ⟨b,hb,k⟩ := h a
  exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,k⟩⟩

theorem avoid {x : Index → C} (hx : ∀ z, {i | x i = z}.Countable)
    (a : Assignment) (j : Index) : ∃ i > j, a.val (x i) = none := by
  have small : {i | a.val (x i) ≠ none}.Countable :=
    (a.small.biUnion fun z _ => hx z).mono fun i hi =>
      mem_iUnion.mpr ⟨x i,mem_iUnion.mpr ⟨hi,rfl⟩⟩
  have h : ¬{i | a.val (x i) = none}.Countable := by
    intro hc
    exact large ((small.union hc).mono fun i _ => em' (a.val (x i) = none))
  obtain ⟨i,hi,k⟩ := above h j
  exact ⟨i,k,hi⟩

end IU13B.Height

namespace IU13B.Internal
open IUActualGroundForcing IU13B.First.Ground ZFSet Height

def idx (i : Index) : Z := (Ordinal.typein (α := Index) (· < ·) i).toZFSet

theorem idx_lt (i j : Index) : idx i ∈ idx j ↔ i < j := by
  rw [idx, idx, Ordinal.toZFSet_mem_toZFSet_iff, Ordinal.typein_lt_typein]

def sequenceSet (x y : Index → C) : Z :=
  range fun i => pair (idx i) (pair (tape (x i)) (tape (y i)))

/- Ordinary Separation on X for entries of a relation D above a cut j.
The sentence does not mention the generic, triples or agreement. -/
open IUActualGroundForcing.Membership in
def relationSep : Formula :=
  (A fun X => A fun D => A fun j =>
    IUActualGroundForcing.Membership.separate X fun p =>
      IUActualGroundForcing.Membership.E fun i => Eb p fun v =>
        both (member j i) (member (IUActualGroundForcing.Membership.pack i v) D)) 0

theorem relationSep_closed : relationSep.Scoped 0 := by decide

variable {M : Z} {P : InternalForcing M} {x y : Index → C}

theorem entry (P : InternalForcing M) (d : sequenceSet x y ∈ M) (i : Index) :
    idx i ∈ M ∧ tape (x i) ∈ M ∧ tape (y i) ∈ M := by
  obtain ⟨a,b⟩ := parts P (P.down d (mem_range.mpr ⟨i,rfl⟩))
  exact ⟨a,parts P b⟩

theorem tail_set (P : InternalForcing M) (B : ModelsGround M) (h : relationSep.Realize M [])
    (d : sequenceSet x y ∈ M) (j : Index) :
    ∃ D ∈ M, D ⊆ P.carrier ∧ ∀ p : P.Conditions,
      p.val ∈ D ↔ ∃ i > j, pair (tape (x i)) (tape (y i)) ∈ p.val := by
  have cut : DecisionFormula.Separate M P.carrier
      (fun p => ∃ i ∈ M, ∃ v ∈ p, idx j ∈ i ∧ pair i v ∈ sequenceSet x y) :=
    ((IUActualGroundForcing.Membership.realize_iff P (B.base P) _
      relationSep_closed).mp h) _ P.carrier_mem _ d _ (entry P d j).1
  obtain ⟨D,hd,spec⟩ := cut
  refine ⟨D,hd,fun z hz => ((spec z (P.down hd hz)).mp hz).1,fun p => ?_⟩
  rw [spec p.val (P.down P.carrier_mem p.property),and_iff_right p.property]
  constructor
  · rintro ⟨a,_,v,hv,k,m⟩
    obtain ⟨i,hi⟩ := mem_range.mp m
    obtain ⟨rfl,rfl⟩ := pair_inj.mp hi
    exact ⟨i,(idx_lt _ _).mp k,hv⟩
  · rintro ⟨i,k,m⟩
    exact ⟨_,(entry P d i).1,_,m,(idx_lt _ _).mpr k,mem_range.mpr ⟨i,rfl⟩⟩

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
  {e : Stem ↪ ℕ} {hc : carrier e (stock A B U V) ∈ M}
  {ho : order e (stock A B U V) ∈ M} {G : Set (poset e P hc ho).Conditions}

theorem hit_tail (H : ModelsCuts M) (h : relationSep.Realize M [])
    (hg : Generic (poset e P hc ho) G) (d : sequenceSet x y ∈ M)
    (small : ∀ z, {i | x i = z}.Countable) (j : Index) :
    ∃ i > j, g (generic_meets B H U.omega_mem hg).stream (x i) = y i := by
  obtain ⟨D,hd,sub,spec⟩ := tail_set P B h d j
  have dense (p : P.Conditions) : ∃ q : P.Conditions, P.le q p ∧ q.val ∈ D := by
    obtain ⟨a,ha⟩ := ((A.carrier _).mp p.property).2.2
    obtain ⟨i,hi,free⟩ := avoid small a j
    obtain ⟨_,hx,hy⟩ := entry P d i
    have mem : graph (a.put (x i) (y i) free) ∈ P.carrier :=
      put_mem (A := A) (B := B) (U := U) (V := V)
        (show graph a ∈ P.carrier by rw [ha]; exact p.property) hx hy free
    obtain ⟨ext,eq⟩ := a.put_ext (x i) (y i) free
    let q : P.Conditions := ⟨_,mem⟩
    refine ⟨q,(A.order q p).mpr ?_,(spec q).mpr ⟨i,hi,mem_graph.mpr eq⟩⟩
    rw [← ha]
    exact graph_ext.mpr ext
  obtain ⟨p,hp,k⟩ := (project_generic H hg).meets hd sub dense
  obtain ⟨i,hi,m⟩ := (spec p).mp k
  exact ⟨i,hi,((projected_graph H hg _ _).mp
    (mem_sUnion.mpr ⟨_, (mem_filterSet P _ p).mpr hp,m⟩)).2⟩

theorem one_piece (H : ModelsCuts M) (h : relationSep.Realize M [])
    (hg : Generic (poset e P hc ho) G) (d : sequenceSet x y ∈ M)
    (small : ∀ z, {i | x i = z}.Countable) :
    let r := (generic_meets B H U.omega_mem hg).stream
    ∃ j, ¬ {i | x i ∈ K r j ∧ y i = g r (x i)}.Countable := by
  let f := generic_meets B H U.omega_mem hg
  have big : ¬ {i | g f.stream (x i) = y i}.Countable := by
    apply cofinal_large
    intro j
    obtain ⟨i,hi,k⟩ := hit_tail H h hg d small j
    exact ⟨i,k,hi⟩
  dsimp only
  by_contra! hj
  apply big
  apply (Set.countable_iUnion hj).mono
  intro i hi
  obtain ⟨p,_⟩ := (project_generic H hg).nonempty
  have old : (stock A B U V).Old (x i) :=
    (old_iff P A B U V p _).mp (entry P d i).2.1
  obtain ⟨j,k,_⟩ := f.cover old
  exact Set.mem_iUnion.mpr ⟨j,k,Eq.symm hi⟩

end IU13B.Internal
