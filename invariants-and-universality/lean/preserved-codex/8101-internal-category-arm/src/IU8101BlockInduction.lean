import IU8101Factor

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

namespace ProductSpace
variable {B : ProductSpace M} {x y z : M.obj} {a b c n m : N M} {P Q : M.obj → Prop}
variable {I J U H K x' y' : M.obj}

variable {E : M.obj}

theorem centerBlockV (B : ProductSpace M) {I : Γ → M.obj} {b : Γ → N M}
    (u : V A I) (n : Num A b) : V A (fun a => (B.block (I a)).center (b a)) := by
  unfold center block tab
  dsimp only
  apply V.pick (V.const _)
  repeat' first | with_reducible apply Num.look | fo2

theorem ballBlockD (B : ProductSpace M) {I x : Γ → M.obj} {b : Γ → N M}
    (u : V A I) (n : Num A b) (v : V A x) :
    D A (fun a => (B.block (I a)).Ball (b a) (x a)) := by
  have h := B.centerBlockV u n
  unfold Ball Near Close Sets.atPair
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.v.mem u.up).imp ((j.lt n.up.lo.s).imp
    ((n.up.lo.s.v.ord ((h.up.rd j.v).ord (v.up.rd j.v))).mem ((V.const B.Dm).rd j.v)))

theorem refBlockD (B : ProductSpace M) {I : Γ → M.obj} {b a : Γ → N M}
    (u : V A I) (v : Num A b) (w : Num A a) :
    D A (fun t => (B.block (I t)).Ref (b t) (a t)) := by
  apply D.all
  let x := V.last A
  exact (x.mem (partV B.X u.up)).imp ((B.ballBlockD u.up v.up x).imp (B.ballBlockD u.up w.up x))

theorem smallBlockD (B : ProductSpace M) {I : Γ → M.obj} {P : Γ → M.obj → Prop}
    (u : V A I) (d : D A.up.up (fun z => P z.1.1 z.2)) :
    D A (fun t => (B.block (I t)).Small (P t)) := by
  unfold Small Sets.sub Dense Core
  apply D.ex
  apply D.and
  · fd
  apply D.and
  · repeat' first | with_reducible apply refBlockD | fo2
  apply D.all
  apply D.imp ((V.last _).mem (partV B.X u.up.up))
  apply D.imp d
  repeat' first | with_reducible apply ballBlockD | fo2

theorem invariantD (B : ProductSpace M) (E : M.obj) {I U : Γ → M.obj}
    (v : V A I) (t : V A U) : D A (fun z => (B.block (I z)).Invariant E (U z)) := by
  unfold Invariant Y block
  dsimp only
  repeat' first | with_reducible apply partV | with_reducible apply qV | fo2

theorem ergodicD (B : ProductSpace M) (E : M.obj) {I : Γ → M.obj} (v : V A I) :
    D A (fun z => (B.block (I z)).Ergodic E) := by
  unfold Ergodic
  apply D.all
  apply D.imp
  · exact borelD B.X B.Dm (P:=fun z x => M.mem x z.2) v.up
      ((V.last _).mem (V.last _).up.up.up)
  apply D.imp (B.invariantD E v.up (V.last _))
  exact (B.smallBlockD (P:=fun z x => M.mem x z.2) v.up
    ((V.last _).mem (V.last _).up.up)).or (B.smallBlockD (P:=fun z x => ¬ M.mem x z.2)
    v.up ((V.last _).mem (V.last _).up.up).neg)

def segment (B : ProductSpace M) (n : N M) := Chart.part M B.I (fun j => M.mem j n.v)

theorem segmentV (B : ProductSpace M) {j : Γ → N M} (u : Num A j) :
    V A (fun z => B.segment (j z)) := by
  unfold segment Chart.part
  apply V.pick (V.const _)
  fd
theorem segment_spec (B : ProductSpace M) (n : N M) (j : M.obj) :
    M.mem j (B.segment n) ↔ M.mem j B.I ∧ M.mem j n.v :=
  Chart.part_spec ((V.root M).mem (V.const _)) j

theorem Valid.bounded (p : B.Valid) (n : N M) :
    M.sub (B.segment n) (initial M n.v) := by
  intro j h
  obtain ⟨a,b⟩ := (B.segment_spec n j).mp h
  exact (mem_prefix _ _ _).mpr ⟨p.1 j a,b⟩

/-- Internal finite induction, including index sets with gaps. -/
theorem Valid.finite_ergodic (p : B.Valid) (ad : AD M) (f : Family M B.X E)
    (k : M.sub B.I (initial M n.v))
    (h : ∀ i : N M, M.mem i.v B.I →
      FactorErgodic M (read M B.X i.v) (read M B.Dm i.v) (read M E i.v)) :
    B.Ergodic E := by
  have eq : B.segment n = B.I := by
    apply M.ext
    intro j
    rw [B.segment_spec]
    exact ⟨And.left,fun t => ⟨t,((mem_prefix _ _ _).mp (k _ t)).2⟩⟩
  suffices (B.block (B.segment n)).Ergodic E by rwa [eq] at this
  apply D.ind (r:=fun j => (B.block (B.segment j)).Ergodic E)
    (B.ergodicD E (B.segmentV (Num.norm (V.root M)))) _ _ n
  · apply ergodic_empty
    exact fun i hi => M.empty_spec _ ((B.segment_spec 0 i).mp hi).2
  intro i ih
  let T := B.block (B.segment (S i))
  let I := B.segment i
  obtain ⟨J,u⟩ := sep (B.segment (S i)) ((V.root M).mem (V.const I)).neg
  have t : T.Valid := ⟨fun j hj => prefix_sub (S i) j (p.bounded _ j hj),p.2⟩
  have l : M.sub I T.I := by
    intro j hj
    obtain ⟨a,b⟩ := (B.segment_spec i j).mp hj
    let m : N M := ⟨j,p.1 _ a⟩
    exact (B.segment_spec (S i) j).mpr ⟨a,ltS.mpr (le_of_lt (a:=m) (b:=i) b)⟩
  have s : T.Divides I J := ⟨t,l,u⟩
  apply s.ergodic ad (p.bounded (S i)) ih
  have r (j) (hj : M.mem j J) : j = i.v ∧ M.mem i.v B.I := by
    obtain ⟨w,y⟩ := (u j).mp hj
    obtain ⟨a,b⟩ := (B.segment_spec (S i) j).mp w
    let m : N M := ⟨j,p.1 _ a⟩
    rcases (ltS (a:=m) (b:=i)).mp b with e|e
    · have q : j = i.v := congrArg N.v e
      exact ⟨q,q ▸ a⟩
    exact (y ((B.segment_spec i j).mpr ⟨a,e⟩)).elim
  by_cases a : M.mem i.v B.I
  · have v : (T.block J).Only i := by
      intro j
      refine ⟨fun z => (r _ z).1,?_⟩
      rintro rfl
      exact (u _).mpr ⟨(B.segment_spec (S i) _).mpr ⟨a,next i⟩,
        fun z => ir i ((B.segment_spec i _).mp z).2⟩
    exact v.ergodic s.second ad f (h i a)
  exact ergodic_empty _ (fun j hj => a (r j hj).2) _
end ProductSpace
end IU8101.FO
