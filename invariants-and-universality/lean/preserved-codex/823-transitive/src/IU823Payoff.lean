import IU823Words
open ZFSet (pair)
open IU1082 (nat)
noncomputable section
namespace IU823
universe u v w
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β}
variable {n m : α → ℕ}
open InvariantsUniversality.Chapter8
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
set_option maxHeartbeats 150000
set_option maxRecDepth 2048
universe k
variable {δ : Type k} {o f g h : δ → Baire}

abbrev Play (M : U) := {p : Baire // seqCode p ∈ M}
def isSeq (g : U) := ∀ i : ℕ, ∃ j : ℕ, ∀ k : ℕ, At g i k ↔ k = j

theorem D.isSeq {g : α → U} (h : V A g) : D A (fun a => IU823.isSeq (g a)) := by
  unfold IU823.isSeq
  apply D.all (N Z)
  apply D.ex (N Z)
  apply D.all (N Z)
  have i := ((Num.last A).up (N Z)).up (N Z)
  have j := (Num.last (A.prod (N Z))).up (N Z)
  have k := Num.last ((A.prod (N Z)).prod (N Z))
  exact ((((h.up _).up _).up _).atN i k).iff (k.eq j)

theorem seq_inj : Function.Injective seqCode := by
  intro p q h
  funext i
  apply IU1082.nat_injective
  exact congrFun (IU1082.graph_injective h) i

theorem isSeq_iff (g : Bank M) :
    isSeq g.val ↔ ∃ p : Baire, seqCode p = g.val := by
  constructor
  · intro h
    choose p hp using h
    refine ⟨p,ZFSet.ext fun y => ?_⟩
    by_cases hy : y ∈ ZFSet.prod om om
    · obtain ⟨u,hu,v,hv,rfl⟩ := ZFSet.mem_prod.mp hy
      obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hu
      obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hv
      exact (at_seq (p:=p) (i:=i) (j:=j)).trans (eq_comm.trans (hp i j).symm)
    · exact iff_of_false (fun h' => hy (seq_sub p h')) (fun h' => hy (g.property.2 h'))
  · rintro ⟨p,hp⟩
    rw [← hp]
    exact fun i => ⟨p i,fun k => at_seq.trans eq_comm⟩

def plays (Z : TransitiveZF M) : Box Z (Play M) :=
  Box.make Z (fun a => seqCode a.val) (by
    apply Box.of_equiv (p:=fun g : Bank M => isSeq g.val) (A:=bank Z)
      (D.isSeq (V.self _))
    intro t
    constructor
    · rintro ⟨g,h,rfl⟩
      obtain ⟨p,e⟩ := (isSeq_iff g).mp h
      exact ⟨⟨p,by rw [e]; exact g.property.1⟩,e⟩
    · rintro ⟨p,rfl⟩
      let g : Bank M := ⟨_,p.property,seq_sub p.val⟩
      exact ⟨g,(isSeq_iff g).mpr ⟨_,rfl⟩,rfl⟩)

def Family (M : U) (I : R M → U) :=
  ZFSet.range (fun x : R M => ZFSet.pair (IU1082.real x.val) (I x)) ∈ M

theorem Family.graph {I : R M → U} (hi : Family M I) : V (Box.real Z) I := by
  refine ⟨_,hi,fun x t => ?_⟩
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨a,e⟩
    obtain ⟨h,j⟩ := ZFSet.pair_injective e
    have he : a = x := Subtype.ext (IU1082.real_injective h)
    exact j.symm.trans (congrArg I he)
  · rintro rfl; exact ⟨x,rfl⟩

def bad (M : U) (I : R M → U) (p : Baire) :=
  ∃ x : R M, ActualTuringLe (witness p) x.val ∧ deg M (input p) ∉ I x

theorem V.inputTape {p : α → Baire} (h : V A (fun a => seqCode (p a))) :
    V A (fun a => IU1082.real (input (p a))) :=
  V.ofBit (x:=fun a => input (p a)) (h.compute (C.self p).input)
theorem V.witTape {p : α → Baire} (h : V A (fun a => seqCode (p a))) :
    V A (fun a => IU1082.real (witness (p a))) :=
  V.ofBit (x:=fun a => witness (p a)) (h.compute (C.self p).witness)

theorem bad_def {I : R M → U} (hi : Family M I)
    {p : α → Baire} (hp : V A (fun x => seqCode (p x))) :
    D A (fun x => bad M I (p x)) := by
  let B := Box.real Z
  have hin := hp.inputTape (p:=p)
  let r : α → R M := fun x => ⟨input (p x),hin.memM x⟩
  have hd := V.degree (A:=A) (x:=r) hin
  have hl := D.turing (A:=A.prod B) (x:=fun x => witness (p x.1))
      (p:=fun x => x.2) ((hp.witTape (p:=p)).up B) (V.snd A B)
  have hv := (hi.graph (Z:=Z)).comp (B:=A.prod B) (r:=Prod.snd) (V.snd A B)
  have hh := hl.and (((hd.up B).mem hv).not)
  exact D.ex (A:=A) (r:=fun a x => ActualTuringLe (witness (p a)) x.val ∧
    deg M (r a).val ∉ I x) B hh

theorem game_set (Z : TransitiveZF M) {I : R M → U} (hi : Family M I) :
    ∃ W ∈ M, (∀ z ∈ W, ∃ p : Baire, z = seqCode p) ∧
      ∀ p : Baire, seqCode p ∈ M → (seqCode p ∈ W ↔ bad M I p) := by
  let A := plays Z
  have he := bad_def (A:=A) (p:=fun x => x.val) hi (V.self A)
  obtain ⟨W,hw,e⟩ := he.set
  refine ⟨W,hw,?_,?_⟩
  · intro z hz
    obtain ⟨p,_,rfl⟩ := (e z).mp hz
    exact ⟨p.val,rfl⟩
  · intro p h
    rw [e]
    constructor
    · rintro ⟨q,hq,eq⟩
      have ee : q.val = p := seq_inj (show seqCode q.val = seqCode p from eq)
      rw [← ee]; exact hq
    · exact fun h' => ⟨⟨p,h⟩,h',rfl⟩

def Follows (s : Baire) (i : ℕ) (p : Baire) : Prop :=
  ∀ n : ℕ, n % 2 = i → s (tab n p) = p n

def Winner (M W : U) (i : ℕ) (s : Baire) : Prop :=
  ∀ p : Baire, seqCode p ∈ M → Follows s i p → (seqCode p ∈ W ↔ i = 0)

end IU823
