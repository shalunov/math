import IU4101FusionBottom

open IU4101CanonicalRawPoint IU4101OrdinalAlphabet IU4101PhysicalEdgeRows
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

/-- Concrete parameters of the canonical source preparation. -/
structure Book (M : Model.{u}) where
  P : RawPlan M
  Pool : M.obj
  L : M.obj
  W : M.obj
  T : M.obj
  B : M.obj
  C : M.obj
  E : M.obj
  table : Real M

variable (b : Book M)

def prepared (d : M.obj) := output b.P b.Pool b.L b.W b.T b.B b.C b.E d b.table
def alphabet (d i : M.obj) := letters b.P b.B b.C b.E d i
def term (d i : M.obj) (k : N M) :=
  lowerView b.P b.Pool b.L b.W b.B b.C b.E d i k
def width (d i : M.obj) (k : N M) := lo (hi (term b d i k))
def letter (d i : M.obj) (k j : N M) :=
  symbolAt b.P b.B b.C b.E d (rankIndex b.P i) (look (hi (term b d i k)) j)
def item (d i : M.obj) (k : N M) := valueClass b.B b.C b.E (prepared b d) i k

def SameView (d t i : M.obj) (k l : N M) :=
  lo (term b d i k) = lo (term b t i l) ∧ width b d i k = width b t i l ∧
  ∀ j : N M, j < width b d i k → letter b d i k j = letter b t i l j

def Below (d t i : M.obj) := ∀ r, M.mem r i → alphabet b d r = alphabet b t r

/-- A concrete obstruction is a missing symbol, a nontransferable
finite record, a collision or a discrepancy of two evaluated slots.
There is no reference to a cut kernel or the desired range inside. -/
def FaultAt (d t i : M.obj) :=
  (∃ a, M.mem a (alphabet b d i) ∧
    ¬ ∃ k j : N M, j < width b d i k ∧ letter b d i k j = a) ∨
  (∃ k : N M, (∀ j : N M, j < width b d i k → M.mem (letter b d i k j) (alphabet b t i)) ∧
    ¬ ∃ l : N M, SameView b d t i k l) ∨
  (∃ k l : N M, item b d i k = item b t i l ∧ ¬ SameView b d t i k l) ∨
  (∃ k l : N M, SameView b d t i k l ∧ item b d i k ≠ item b t i l)

def RecordFault :=
  ∃ d t i, M.mem d b.P.X ∧ M.mem t b.P.X ∧ M.mem i b.P.a ∧
    ¬ IU4102.void i ∧ Below b d t i ∧ FaultAt b d t i

variable {d t i cut : M.obj}

theorem present (d i : M.obj) (k j : N M) : M.mem (letter b d i k j) (alphabet b d i) :=
  (alphabet_members _ _ _ _ _ _ _).mpr ⟨_,rfl⟩

theorem transfer (no : ¬ FaultAt b d t i) (eq : alphabet b d i = alphabet b t i) :
    Covered b.B b.C b.E (prepared b d) (prepared b t) i := by
  intro k
  have ok (j : N M) (_ : j < width b d i k) : M.mem (letter b d i k j) (alphabet b t i) :=
    eq ▸ present b d i k j
  have ex : ∃ l, SameView b d t i k l :=
    Classical.byContradiction fun h => no (.inr (.inl ⟨k,ok,h⟩))
  obtain ⟨l,s⟩ := ex
  exact ⟨l,Classical.byContradiction fun h => no (.inr (.inr (.inr ⟨k,l,s,h⟩)))⟩

theorem decode (no : ¬ FaultAt b d t i)
    (h : Covered b.B b.C b.E (prepared b d) (prepared b t) i) :
    IU4102.sub (alphabet b d i) (alphabet b t i) := by
  intro a ha
  have ex : ∃ k j : N M, j < width b d i k ∧ letter b d i k j = a :=
    Classical.byContradiction fun f => no (.inl ⟨a,ha,f⟩)
  obtain ⟨k,j,hj,rfl⟩ := ex
  obtain ⟨l,eq⟩ := h k
  have sv : SameView b d t i k l :=
    Classical.byContradiction fun f => no (.inr (.inr (.inl ⟨k,l,eq,f⟩)))
  rw [sv.2.2 j hj]
  exact present b t i l j

/-- Foundation is used on the actual set of distinguishing ranks, not on
the external Lean relation of the presenting model. -/
theorem first_difference (hc : IU4102.ord cut) (bad : ¬ Below b d t cut) :
    ∃ j, M.mem j cut ∧ Below b d t j ∧ alphabet b d j ≠ alphabet b t j := by
  let r := rank_index_code b.P (V.root M)
  have define : D (base M) (fun j => alphabet b d j ≠ alphabet b t j) :=
    ((alphabet_code b.P b.B b.C b.E (V.const d) r).eq
      (alphabet_code b.P b.B b.C b.E (V.const t) r)).neg
  obtain ⟨q,m⟩ := IU823FO.sep cut define
  have ne : q ≠ M.empty := by
    intro eq
    apply bad
    intro j jc
    exact Classical.byContradiction fun h => M.empty_spec _ (eq ▸ (m j).mpr ⟨jc,h⟩)
  obtain ⟨j,jq,least⟩ := M.foundation q ne
  obtain ⟨jc,f⟩ := (m j).mp jq
  exact ⟨j,jc,fun i ij => Classical.byContradiction fun h =>
    least i ij ((m i).mpr ⟨hc.1 _ jc _ ij,h⟩),f⟩

structure Hardware (J Q z : M.obj) : Prop where
  diagram : ∃ A₀ G K Z F Y p,
    FixedDiagram M.omega b.P.a b.L b.C b.E Q b.W b.T A₀ G K Z b.P.X b.B F J Y p b.P.O
  tower : IU4102.tower M.omega b.P.a b.L b.C b.E Q
  trees : AddressTrees M.omega b.P.a b.L b.W
  zero : IU4102.void z
  allocation : ∀ i n j, IU4102.rel b.L i n j → TripleRank M.omega b.P.a z j
  raw : ∃ K, IU311Internal.Raw M b.Pool K

variable {J Q z : M.obj}

theorem prepared_mem (hw : Hardware b J Q z) (d : M.obj) : M.mem (prepared b d) b.P.X := by
  obtain ⟨_,raw⟩ := hw.raw
  exact output_in_model raw _ hw.trees hw.zero hw.allocation

theorem lower_symm (v : Below b d t i) : Below b t d i := fun r ri => (v r ri).symm

theorem compare_prepared (hw : Hardware b J Q z) (safe : ¬ RecordFault b)
    (hd : M.mem d b.P.X) (ht : M.mem t b.P.X) (ca : IU4102.le cut b.P.a) :
    IU4102.meet J cut d t ↔ IU4102.meet J cut (prepared b d) (prepared b t) := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := hw.diagram
  obtain ⟨_,raw⟩ := hw.raw
  have ia := IU4103.subOfLe hw.trees.height ca
  have prep (i : M.obj) (h : M.mem i b.P.a) :=
    physical_rank_iff diagram hw.tower hw.trees (prepared_mem b hw d) (prepared_mem b hw t) h
  have root (i : M.obj) (ic : M.mem i cut) (v : IU4102.void i) :
      IU4102.rel J i d t ↔ IU4102.rel J i (prepared b d) (prepared b t) := by
    have eq := IU4103.emptyEq b.P.H v hw.zero
    subst i
    exact canonical_zero diagram hw.tower raw b.table hw.trees hw.zero hw.allocation (ia z ic) hd ht
  have all := prefix_alphabet_iff diagram hw.tower hw.trees hd ht ca
  have ord := IU4101.leOrd hw.trees.height ca
  constructor
  · intro h i ic
    by_cases v : IU4102.void i
    · exact (root i ic v).mp (h i ic)
    have prev : Below b d t i := fun j ji => all.mp h j (ord.1 i ic j ji)
    have hi := ia i ic
    exact (prep i hi).mpr
      ⟨transfer b (fun f => safe ⟨d,t,i,hd,ht,hi,v,prev,f⟩) (all.mp h i ic),
       transfer b (fun f => safe ⟨t,d,i,ht,hd,hi,v,lower_symm b prev,f⟩) (all.mp h i ic).symm⟩
  · intro h
    apply all.mpr
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,jc,prev,ne⟩ := first_difference b ord (d:=d) (t:=t) bad
    have ja := ia j jc
    apply ne
    by_cases v : IU4102.void j
    · have r := (root j jc v).mpr (h j jc)
      have step : IU4102.succ j (M.succ j) := by
        have j0 := IU4103.emptyEq b.P.H v M.empty_spec
        subst j
        exact fun x => IU633FO.succMem (i:=(0 : N M)) (x:=x)
      have one := IU4103.succLt b.P.H hw.trees.height step ja
      have oneMeet : IU4102.meet J (M.succ j) d t := by
        intro a h
        rcases (step a).mp h with u|rfl
        · exact (v _ u).elim
        · exact r
      exact (prefix_alphabet_iff diagram hw.tower hw.trees hd ht one).mp oneMeet j
        ((step _).mpr (.inr rfl))
    · have eq := (prep j ja).mp (h j jc)
      exact M.ext _ _ fun a =>
        ⟨decode b (fun f => safe ⟨d,t,j,hd,ht,ja,v,prev,f⟩) eq.1 a,
          decode b (fun f => safe ⟨t,d,j,ht,hd,ja,v,lower_symm b prev,f⟩) eq.2 a⟩

end IU4101Fusion
