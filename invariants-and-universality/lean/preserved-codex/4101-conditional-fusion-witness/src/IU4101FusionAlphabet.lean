import IU4101FusionGraph

open IU4101MarkerSpine IU4101OrdinalAlphabet IU4101LimitRungClasses IU4101PhysicalEdgeRows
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

variable {P : RawPlan M} {L C E Q W T A₀ G K Z B F J Y p d t i cut : M.obj}

def valueClass (B C E d i : M.obj) (k : N M) :=
  classAt C E i (evaluated B i d k)

def Covered (B C E d t i : M.obj) :=
  ∀ k : N M, ∃ l : N M, valueClass B C E d i k = valueClass B C E t i l

theorem hit_iff_covered
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K Z P.X B F J Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (trees : AddressTrees M.omega P.a L W)
    (ia : M.mem i P.a) {u v f g : M.obj}
    (du : IU4102.val B d u) (tv : IU4102.val B t v)
    (uf : IU4102.val u i f) (vg : IU4102.val v i g) :
    IU4102.hit E i f g ↔ Covered B C E d t i := by
  have a := ((diagram.eval _ _).mp du).2
  have b := ((diagram.eval _ _).mp tv).2
  have fg := (a.2 i f ia uf).choose_spec.2.1
  have gg := (b.2 i g ia vg).choose_spec.2.1
  have left (k : N M) : IU4102.val f k.v (evaluated B i d k) := by
    unfold evaluated
    rw [read_old diagram.family du,read_old a.1 uf]
    exact legal_read_old fg k.ok
  have right (k : N M) : IU4102.val g k.v (evaluated B i t k) := by
    unfold evaluated
    rw [read_old diagram.family tv,read_old b.1 vg]
    exact legal_read_old gg k.ok
  have eq (k l : N M) : valueClass B C E d i k = valueClass B C E t i l ↔
      IU4102.rel E i (evaluated B i d k) (evaluated B i t l) :=
    class_at_eq (P:=P) tw trees.ladders trees.height ia (IU4103.typed fg (left k)).2
  constructor
  · intro h k
    obtain ⟨j,z,jz,r⟩ := h _ _ (left k)
    let l : N M := ⟨j,(IU4103.typed gg jz).1⟩
    exact ⟨l,(eq k l).mpr (IU4103.unique gg jz (right l) ▸ r)⟩
  · intro h j z jz
    let k : N M := ⟨j,(IU4103.typed fg jz).1⟩
    obtain ⟨l,e⟩ := h k
    exact ⟨l.v,_,right l,(IU4103.unique fg (left k) jz) ▸ (eq k l).mp e⟩

theorem physical_rank_iff
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K Z P.X B F J Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (trees : AddressTrees M.omega P.a L W)
    (hd : M.mem d P.X) (ht : M.mem t P.X) (ia : M.mem i P.a) :
    IU4102.rel J i d t ↔ Covered B C E d t i ∧ Covered B C E t d i := by
  rw [diagram.atRank i d t ia]
  constructor
  · rintro ⟨_,_,u,v,f,g,du,tv,uf,vg,a,b⟩
    exact ⟨(hit_iff_covered diagram tw trees ia du tv uf vg).mp a,
      (hit_iff_covered diagram tw trees ia tv du vg uf).mp b⟩
  · rintro ⟨a,b⟩
    obtain ⟨u,du⟩ := IU4103.total diagram.family hd
    obtain ⟨v,tv⟩ := IU4103.total diagram.family ht
    obtain ⟨f,uf⟩ := IU4103.total ((diagram.eval _ _).mp du).2.1 ia
    obtain ⟨g,vg⟩ := IU4103.total ((diagram.eval _ _).mp tv).2.1 ia
    exact ⟨hd,ht,u,v,f,g,du,tv,uf,vg,(hit_iff_covered diagram tw trees ia du tv uf vg).mpr a,
      (hit_iff_covered diagram tw trees ia tv du vg uf).mpr b⟩

/-- Internal induction down an arbitrarily long marker ancestry. -/
theorem origin_below {r w : N M} (ha : IU4102.ord P.a) (h : IU4101MarkerSpine.Legal P r w) :
    IU4102.le (rank P.I (origin w)) (rank P.I r) := by
  let z := rank P.I (origin w)
  let f := fun k : N M => rank P.I (look w k)
  have l (k : N M) : k < lo w → IU4102.le z (f k) := by
    apply D.ind (r:=fun k => k < lo w → IU4102.le z (f k)) _ _ _ k
    · let n := Num.norm (V.root M)
      let u := rank_code (V.const P.I) ((Num.const w).look n)
      exact (n.lt (Num.const (lo w))).imp (((V.const z).mem u).or ((V.const z).eq u))
    · exact fun _ => .inr rfl
    · intro j old next'
      have e := step_below (h.next j next')
      have a := ha.2 _ (active_mem (h.ranks (S j) next'))
      apply Or.inl
      rcases old (IU823FO.trans (next j) next') with sub|eq
      · exact a _ e _ sub
      · exact eq.symm ▸ e
  have k := l (pred (lo w)) (last_lt h.nonempty)
  change IU4102.le z (rank P.I (IU4101MarkerSpine.head w)) at k
  rwa [h.ends] at k

def letters (P : RawPlan M) (B C E d i : M.obj) :=
  Alphabet P B C E d (rankIndex P i)

theorem letters_mono (ha : IU4102.ord P.a) (ca : IU4102.le cut P.a)
    (h : ∀ i, M.mem i cut → Covered B C E d t i) (ic : M.mem i cut) :
    IU4102.sub (letters P B C E d i) (letters P B C E t i) := by
  let r := rankIndex P i
  obtain ⟨hr,ar⟩ := rank_index_actual (P:=P) (IU4103.subOfLe ha ca i ic)
  intro y hy
  obtain ⟨a,rfl⟩ := (alphabet_members P B C E d r y).mp hy
  let w := lo (normName P r a)
  let k := hi (normName P r a)
  have ok := normalized_legal ar a
  have le := origin_below ha ok
  rw [hr] at le
  have sub : M.mem (rank P.I (origin w)) cut := by
    rcases le with m|m
    · exact (IU4101.leOrd ha ca).1 _ ic _ m
    · exact m.symm ▸ ic
  apply (alphabet_members P B C E t r _).mpr
  change ∃ v : N M, M.ordered (pathValue w) (leafValue P B C E d w k) = symbolAt P B C E t r v
  by_cases z : k = 0
  · refine ⟨cp w 0,?_⟩
    rw [from_valid ok,z]
    simp [leafValue]
    rfl
  · obtain ⟨l,eq⟩ := h _ sub (pred k)
    refine ⟨cp w (S l),?_⟩
    rw [from_valid ok]
    simp only [leafValue,ite_eq_right z,ite_eq_right (sn l),pred_s]
    exact congrArg (fun x => M.ordered (pathValue w) (M.ordered (1 : N M).v x)) eq

theorem root_inclusion (ia : M.mem i P.a)
    (h : IU4102.sub (letters P B C E d i) (letters P B C E t i)) : Covered B C E d t i := by
  let r := rankIndex P i
  obtain ⟨hr,ar⟩ := rank_index_actual (P:=P) ia
  intro k
  have haveRoot := h _ (actual_root (B:=B) (C:=C) (E:=E) (D:=d) ar k)
  obtain ⟨q,eq⟩ := (alphabet_members P B C E t r _).mp haveRoot
  let w := lo (normName P r q)
  let l := hi (normName P r q)
  have ok := normalized_legal ar q
  change M.ordered (pathValue (single r)) (M.ordered (1 : N M).v
    (valueClass B C E d (rank P.I r) k)) = M.ordered (pathValue w) (leafValue P B C E t w l) at eq
  obtain ⟨path,data⟩ := op_inj eq
  have owner : r = origin w := by
    have a := equal_path_origin (single_legal ar).nonempty ok.nonempty path
    simpa only [origin,single_read] using a
  unfold leafValue at data
  split at data
  · exact (nz (N.ext (op_inj data).1)).elim
  · refine ⟨pred l,?_⟩
    have a := (op_inj data).2
    rw [←owner,show rank P.I r = i from hr] at a
    exact a

/-- Literal meet on the entire prefix iff all of its actual tagged
alphabets agree. No genericity, enumeration uniqueness or finite rank
bound is imposed on either of the original diagrams. -/
theorem prefix_alphabet_iff
    (diagram : FixedDiagram M.omega P.a L C E Q W T A₀ G K Z P.X B F J Y p P.O)
    (tw : IU4102.tower M.omega P.a L C E Q) (trees : AddressTrees M.omega P.a L W)
    (hd : M.mem d P.X) (ht : M.mem t P.X) (ca : IU4102.le cut P.a) :
    IU4102.meet J cut d t ↔
      ∀ i, M.mem i cut → letters P B C E d i = letters P B C E t i := by
  have ia := IU4103.subOfLe trees.height ca
  constructor
  · intro h
    have c (i : M.obj) (ic : M.mem i cut) :=
      (physical_rank_iff diagram tw trees hd ht (ia i ic)).mp (h i ic)
    intro i ic
    exact M.ext _ _ fun y => ⟨letters_mono trees.height ca (fun j l => (c j l).1) ic y,
      letters_mono trees.height ca (fun j l => (c j l).2) ic y⟩
  · intro h i ic
    apply (physical_rank_iff diagram tw trees hd ht (ia i ic)).mpr
    exact ⟨root_inclusion (P:=P) (ia i ic) (fun _ hy => h i ic ▸ hy),
      root_inclusion (P:=P) (ia i ic) (fun _ hy => (h i ic).symm ▸ hy)⟩

end IU4101Fusion
