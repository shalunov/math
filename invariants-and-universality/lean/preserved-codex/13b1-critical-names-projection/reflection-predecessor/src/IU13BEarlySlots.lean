import IU13BOStage

/-! Recovering the actual paired sequence in a transitive stage from
two sets of positive digit slots, including rows with no positive bits. -/
noncomputable section
namespace IU13B.Early
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Internal
open IU13B.Factor IU13B.Outer IU13B.Height ZFSet
variable {s : Ground} {X Y : Z} {x y : Index → C}

theorem index_range : range idx = (Ordinal.omega.{0} 1).toZFSet := by
  have h : Ordinal.type (α := Index) (· < ·) = Ordinal.omega.{0} 1 :=
    Ordinal.type_toType _
  apply ZFSet.ext
  intro t
  rw [mem_range,Ordinal.mem_toZFSet_iff,← h]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,Ordinal.typein_lt_type _ i,rfl⟩
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨i,rfl⟩ := Ordinal.typein_surj _ ha
    exact ⟨i,rfl⟩

theorem indexed_replacement (s : Ground) (rep : Replaces s.M)
    (m : range idx ∈ s.M) {v : List Z} (hv : Params s.M v)
    (φ : Membership.Formula) (k : φ.Scoped (v.length+2)) {f : Index → Z}
    (mf : ∀ i, f i ∈ s.M)
    (h : ∀ i z, z ∈ s.M → (φ.eval s.M (idx i :: z :: v) ↔ z = f i)) :
    range f ∈ s.M := by
  have total : ∀ a ∈ range idx, ∃! z, z ∈ s.M ∧ φ.eval s.M (a :: z :: v) := by
    intro a ha
    obtain ⟨i,rfl⟩ := mem_range.mp ha
    exact ⟨_,⟨mf i,(h i _ (mf i)).mpr rfl⟩,fun z hz => (h i z hz.1).mp hz.2⟩
  obtain ⟨D,md,d⟩ := replace_eval s rep hv φ k m total
  have e : range f = D := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      obtain ⟨i,rfl⟩ := mem_range.mp hz
      exact (d _ (mf i)).mpr ⟨_,mem_range.mpr ⟨i,rfl⟩,(h i _ (mf i)).mpr rfl⟩
    · intro hz
      have mz := s.P.down md hz
      obtain ⟨a,ha,l⟩ := (d _ mz).mp hz
      obtain ⟨i,rfl⟩ := mem_range.mp ha
      exact mem_range.mpr ⟨i,((h i z mz).mp l).symm⟩
  rwa [e]

def Slots (X : Z) (x : Index → C) :=
  ∀ i n, x i n = true ↔ pair (idx i) (digit n) ∈ X

def Fiber (M X i u : Z) :=
  ∀ n ∈ M, n ∈ u ↔ n ∈ omegaSet ∧ pair i n ∈ X

namespace Form
open IUActualGroundForcing.Membership
local notation "op" => IUActualGroundForcing.Membership.pack
local notation "exm" => IUActualGroundForcing.Membership.E
local notation "allm" => IUActualGroundForcing.Membership.A
def bit : Formula := member (op (bound 1) (bound 2)) (bound 0) 3
def fiber (ω X i u : Tm) : Fm :=
  allm fun n => equiv (member n u) (both (member n ω) (member (op i n) X))
def row : Formula :=
  (fun (ω X Y z i : Tm) => exm fun u => exm fun v => both (fiber ω X i u)
    (both (fiber ω Y i v) (equal z (op i (op u v)))))
    (bound 0) (bound 1) (bound 2) (bound 3) (bound 4) 5
theorem bit_ok : bit.Scoped 3 := by decide
theorem row_ok : row.Scoped 5 := by decide
end Form

theorem slot_fiber (s : Ground) (hx : Slots X x) (i : Index) {u : Z} (hu : u ∈ s.M) :
    Fiber s.M X (idx i) u ↔ u = tape (x i) := by
  have eq (n) : n ∈ tape (x i) ↔ n ∈ omegaSet ∧ pair (idx i) n ∈ X := by
    constructor
    · intro hn
      have mn := tape_subset _ hn
      obtain ⟨j,rfl⟩ := mem_range.mp mn
      exact ⟨mn,(hx i j).mp ((mem_tape _ _).mp hn)⟩
    · rintro ⟨hn,k⟩
      obtain ⟨j,rfl⟩ := mem_range.mp hn
      exact (mem_tape _ _).mpr ((hx i j).mpr k)
  constructor
  · intro h
    refine ZFSet.ext fun n => ⟨fun m => (eq n).mpr ((h n (s.P.down hu m)).mp m),?_⟩
    intro m
    exact (h n (s.P.down s.U.omega_mem (tape_subset _ m))).mpr ((eq n).mp m)
  · rintro rfl n _
    exact eq n

theorem row_mem (s : Ground) (sep : Separates s.M) (m : range idx ∈ s.M)
    (mx : X ∈ s.M) (hx : Slots X x) (i : Index) : tape (x i) ∈ s.M := by
  have mi : idx i ∈ s.M := s.P.down m (mem_range.mpr ⟨i,rfl⟩)
  have cv : Params s.M [idx i,X] := cons (cons (by simp [Params]) mx) mi
  have cut' : DecisionFormula.Separate s.M omegaSet (fun n => pair (idx i) n ∈ X) :=
    cut s.P s.B sep _ cv _ Form.bit_ok s.U.omega_mem
  obtain ⟨u,hu,h⟩ := cut'
  rwa [← (slot_fiber s hx i hu).mp h]

theorem sequence_mem_of_slots (s : Ground) (sep : Separates s.M) (rep : Replaces s.M)
    (m : range idx ∈ s.M) (mx : X ∈ s.M) (my : Y ∈ s.M)
    (hx : Slots X x) (hy : Slots Y y) : sequenceSet x y ∈ s.M := by
  have cv : Params s.M [Y,X,omegaSet] :=
    cons (cons (cons (by simp [Params]) s.U.omega_mem) mx) my
  have l := row_mem s sep m mx hx
  have r := row_mem s sep m my hy
  have b := s.B.checkFragment s.P
  refine indexed_replacement s rep m cv _ Form.row_ok
    (fun i => b.pair (s.P.down m (mem_range.mpr ⟨i,rfl⟩)) (b.pair (l i) (r i))) ?_
  intro i z _
  change (∃ u ∈ s.M, ∃ v ∈ s.M, Fiber s.M X (idx i) u ∧ Fiber s.M Y (idx i) v ∧
    z = pair (idx i) (pair u v)) ↔ z = pair (idx i) (pair (tape (x i)) (tape (y i)))
  constructor
  · rintro ⟨u,mu,v,mv,a,c,rfl⟩
    rw [(slot_fiber s hx i mu).mp a,(slot_fiber s hy i mv).mp c]
  · exact fun h => ⟨_,l i,_,r i,(slot_fiber s hx i (l i)).mpr rfl,
      (slot_fiber s hy i (r i)).mpr rfl,h⟩

end IU13B.Early
