import IU4101FusionBoundary

open IU4101CanonicalRawPoint IU4101OrdinalAlphabet IU4101PhysicalEdgeRows
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101SingleMatching IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101ClosedShapeCode
open IU4101MatchingCertificate IU4101TypedGuardTests IU4101SignedBasis IU4101FiniteBasis
open IU4101CoreRequestSequence IU4101ActualRankQueries IU4101NumericBorel IU4102.Native Classical
noncomputable section
namespace IU4101Fusion
universe u
variable {M : Model.{u}}
attribute [local instance] instMem
set_option maxHeartbeats 32000000
set_option maxRecDepth 13000

variable (b : Book M) {J Q z d t i cut : M.obj}

/-- A specific missing slot. If the finite view can be transferred,
every transfer fails to reproduce the evaluated class. -/
def LostSlot (d t i : M.obj) :=
  Below b d t i ∧ alphabet b d i = alphabet b t i ∧
  ∃ k : N M, (∀ j : N M, j < width b d i k → M.mem (letter b d i k j) (alphabet b t i)) ∧
    (∀ l : N M, item b d i k ≠ item b t i l) ∧
    ((¬ ∃ l : N M, SameView b d t i k l) ∨
      ∃ l : N M, SameView b d t i k l ∧ item b d i k ≠ item b t i l)

/-- A specific letter absent on the other side. Either it never occurs
or every occurrence has a matched physical slot that loses that exact
position, by truncation or a changed letter. -/
def LostLetter (d t i : M.obj) :=
  Below b d t i ∧ ∃ a, M.mem a (alphabet b d i) ∧ ¬ M.mem a (alphabet b t i) ∧
    ((¬ ∃ k j : N M, j < width b d i k ∧ letter b d i k j = a) ∨
      ((∃ k j : N M, j < width b d i k ∧ letter b d i k j = a) ∧
       ∀ k j : N M, j < width b d i k → letter b d i k j = a →
        ∃ l : N M, item b d i k = item b t i l ∧
          (width b t i l ≤ j ∨ (j < width b t i l ∧ letter b t i l j ≠ a))))

theorem lost_slot (old : Below b d t i) (h : alphabet b d i = alphabet b t i)
    (fail : ¬ Covered b.B b.C b.E (prepared b d) (prepared b t) i) :
    LostSlot b d t i := by
  have ex : ∃ k : N M, ∀ l : N M, item b d i k ≠ item b t i l := by
    apply Classical.byContradiction
    intro bad
    exact fail (fun k => Classical.byContradiction fun no => bad ⟨k,fun l eq => no ⟨l,eq⟩⟩)
  obtain ⟨k,unmatched⟩ := ex
  refine ⟨old,h,k,fun j _ => h ▸ present b d i k j,unmatched,?_⟩
  by_cases mv : ∃ l : N M, SameView b d t i k l
  · obtain ⟨l,s⟩ := mv
    exact .inr ⟨l,s,unmatched l⟩
  · exact .inl mv

theorem lost_letter (old : Below b d t i) (miss : ¬ IU4102.sub (alphabet b d i) (alphabet b t i))
    (hits : Covered b.B b.C b.E (prepared b d) (prepared b t) i) :
    LostLetter b d t i := by
  have ex : ∃ a, M.mem a (alphabet b d i) ∧ ¬ M.mem a (alphabet b t i) :=
    Classical.byContradiction fun bad => miss fun a x =>
      Classical.byContradiction fun y => bad ⟨a,x,y⟩
  obtain ⟨a,l,r⟩ := ex
  refine ⟨old,a,l,r,?_⟩
  by_cases occ : ∃ k j : N M, j < width b d i k ∧ letter b d i k j = a
  · refine .inr ⟨occ,?_⟩
    intro k j _ _
    obtain ⟨m,e⟩ := hits k
    refine ⟨m,e,?_⟩
    rcases IU823FO.total (width b t i m) j with (e'|lt)|gt
    · exact .inl (.inl e')
    · exact .inl (.inr lt)
    · exact .inr ⟨gt,fun h => r (h ▸ present b t i m j)⟩
  · exact .inl occ

def Within (R : M.obj → M.obj → M.obj → Prop) (d t cut : M.obj) :=
  ∃ i, M.mem i cut ∧ ¬ IU4102.void i ∧ (R d t i ∨ R t d i)

theorem lost_of_preservation (hw : Hardware b J Q z) (hd : M.mem d b.P.X) (ht : M.mem t b.P.X)
    (ca : IU4102.le cut b.P.a) (src : IU4102.meet J cut d t)
    (dst : ¬ IU4102.meet J cut (prepared b d) (prepared b t)) :
    Within (LostSlot b) d t cut := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := hw.diagram
  obtain ⟨_,raw⟩ := hw.raw
  have a := (prefix_alphabet_iff diagram hw.tower hw.trees hd ht ca).mp src
  have wrong : ∃ i, M.mem i cut ∧ ¬ IU4102.rel J i (prepared b d) (prepared b t) :=
    Classical.byContradiction fun h => dst fun i ic =>
      Classical.byContradiction fun bad => h ⟨i,ic,bad⟩
  obtain ⟨i,ic,bad⟩ := wrong
  have ia := IU4103.subOfLe hw.trees.height ca i ic
  have prev : Below b d t i := fun j ji => a j ((IU4101.leOrd hw.trees.height ca).1 i ic j ji)
  have pos : ¬ IU4102.void i := by
    intro v
    have e := IU4103.emptyEq b.P.H v hw.zero
    subst i
    exact bad ((canonical_zero diagram hw.tower raw b.table hw.trees hw.zero hw.allocation ia hd ht).mp (src z ic))
  refine ⟨i,ic,pos,?_⟩
  have fail := mt (physical_rank_iff diagram hw.tower hw.trees (prepared_mem b hw d)
    (prepared_mem b hw t) ia).mpr bad
  by_cases f : Covered b.B b.C b.E (prepared b d) (prepared b t) i
  · exact .inr (lost_slot b (lower_symm b prev) (a i ic).symm (fun g => fail ⟨f,g⟩))
  · exact .inl (lost_slot b prev (a i ic) f)

theorem lost_of_reflection (hw : Hardware b J Q z) (hd : M.mem d b.P.X) (ht : M.mem t b.P.X)
    (ca : IU4102.le cut b.P.a) (src : ¬ IU4102.meet J cut d t)
    (dst : IU4102.meet J cut (prepared b d) (prepared b t)) :
    Within (LostLetter b) d t cut := by
  obtain ⟨_,_,_,_,_,_,_,diagram⟩ := hw.diagram
  obtain ⟨_,raw⟩ := hw.raw
  have no : ¬ Below b d t cut := mt (prefix_alphabet_iff diagram hw.tower hw.trees hd ht ca).mpr src
  obtain ⟨i,ic,prev,ne⟩ := first_difference b (IU4101.leOrd hw.trees.height ca) no
  have ia := IU4103.subOfLe hw.trees.height ca i ic
  have pos : ¬ IU4102.void i := by
    intro v
    have e := IU4103.emptyEq b.P.H v hw.zero
    subst i
    have m := (canonical_zero diagram hw.tower raw b.table hw.trees hw.zero hw.allocation ia hd ht).mpr (dst z ic)
    have step : IU4102.succ z (M.succ z) := by
      have z0 := IU4103.emptyEq b.P.H hw.zero M.empty_spec
      subst z
      exact fun x => IU633FO.succMem (i:=(0 : N M)) (x:=x)
    have one := IU4103.succLt b.P.H hw.trees.height step ia
    have agree : IU4102.meet J (M.succ z) d t := by
      intro j h
      rcases (step j).mp h with l|rfl
      · exact (hw.zero _ l).elim
      · exact m
    exact ne ((prefix_alphabet_iff diagram hw.tower hw.trees hd ht one).mp agree z ((step _).mpr (.inr rfl)))
  have ok := (physical_rank_iff diagram hw.tower hw.trees (prepared_mem b hw d)
    (prepared_mem b hw t) ia).mp (dst i ic)
  refine ⟨i,ic,pos,?_⟩
  by_cases f : IU4102.sub (alphabet b d i) (alphabet b t i)
  · exact .inr (lost_letter b (lower_symm b prev) (fun g => ne (M.ext _ _ fun x => ⟨f x,g x⟩)) ok.2)
  · exact .inl (lost_letter b prev f ok.1)

variable (s : Setting M) (h : Batch M) {D₀ : M.obj}

def Inspect (d t u v : M.obj) :=
  ∀ cut, IU4102.le cut s.P.a →
    (IU4102.meet s.J cut d t → ¬ IU4102.meet s.J cut u v → Within (LostSlot (bookOf s h)) d t cut) ∧
    (¬ IU4102.meet s.J cut d t → IU4102.meet s.J cut u v → Within (LostLetter (bookOf s h)) d t cut)

/-- No record hypothesis. A single finite extension at each resident
match suffices to build this actual Borel map on the original carrier.
Any discrepancy for any pair on it has a witness at a nonzero rank. -/
theorem inspect_graph (a : Actual s h D₀) (step : Local (contextOf s h)) :
    ∃ g, IU4102.graph g (IU4102.el s.P.X) (IU4102.el D₀) ∧ IU4101.Borel M.omega s.R s.R g ∧
      ∀ d t u v, IU4102.val g d u → IU4102.val g t v → Inspect s h d t u v := by
  obtain ⟨data,hw⟩ := native_data s h a
  obtain ⟨g,graph,borel,compare⟩ := actual_graph (contextOf s h) data step
  refine ⟨g,graph,borel,?_⟩
  intro d t u v du tv cut ca
  have hd := (IU4103.typed graph du).1
  have ht := (IU4103.typed graph tv).1
  have eq := compare cut ca d t _ _ u v ((a.reads d _).mpr ⟨hd,rfl⟩) ((a.reads t _).mpr ⟨ht,rfl⟩) du tv
  exact ⟨fun src dst => lost_of_preservation _ hw hd ht ca src (mt eq.mp dst),
    fun src dst => lost_of_reflection _ hw hd ht ca src (eq.mpr dst)⟩

theorem inspect_iff {d t u v : M.obj} (inspect : Inspect s h d t u v)
    (ca : IU4102.le cut s.P.a) (bottom : ∀ i, M.mem i cut → IU4102.void i) :
    IU4102.meet s.J cut d t ↔ IU4102.meet s.J cut u v := by
  constructor
  · intro f
    apply Classical.byContradiction
    intro g
    obtain ⟨i,ic,pos,_⟩ := (inspect cut ca).1 f g
    exact pos (bottom i ic)
  · intro g
    apply Classical.byContradiction
    intro f
    obtain ⟨i,ic,pos,_⟩ := (inspect cut ca).2 f g
    exact pos (bottom i ic)

end IU4101Fusion
