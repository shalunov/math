import IU13BOTrace

/-! A single continuous-piece stream and fixed Borel name reader for
the actual larger generic and its restriction to the candidate. -/
noncomputable section
namespace IU13B.Outer
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor IU13B.Search ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M} {g : Ground}
variable {S U' : Stock} {W : Z} {Q : InternalForcing W}
  {c : carrier number S ∈ M} {o : order number S ∈ M}
  {d : carrier number U' ∈ W} {f : order number U' ∈ W}
  {G : Set (poset number Q d f).Conditions}

theorem trace_stream (B : ModelsGround M) (H : ModelsCuts M) (n : omegaSet ∈ M)
    (bg : ModelsGround W) (h : ModelsCuts W) (l : omegaSet ∈ W)
    (hg : Generic (poset number Q d f) G)
    (ht : Generic (poset number P c o) (trace P c o G)) :
    (generic_meets B H n ht).stream = (generic_meets bg h l hg).stream := by
  symm
  apply (generic_meets B H n ht).unique
  rintro p ⟨hp,t⟩
  exact (generic_meets bg h l hg).stem ((trace_iff hp).mp t)

theorem trace_reader [Countable ↥M] (P : InternalForcing M)
    (c : carrier number S ∈ M) (o : order number S ∈ M)
    (B : ModelsGround M) (H : ModelsCuts M) (n : omegaSet ∈ M) :
    let Z₁ := poset number P c o
    ∃ (test : Z₁.Conditions → Set C) (read : Z → C → C),
      (∀ p, MeasurableSet (test p)) ∧ (∀ τ, Measurable (read τ)) ∧
      ∀ (W : Z) (Q : InternalForcing W) (U' : Stock)
        (d : carrier number U' ∈ W) (f : order number U' ∈ W)
        (bg : ModelsGround W) (sep : Separates W) (sub : M ⊆ W), S.pool ⊆ U'.pool →
      ∀ p r : R, Master M S p → r ∈ S.pool → p.Ext r →
      ∀ G, ∀ hg : Generic (poset number Q d f) G, p ∈ liftFilter G →
        let w := streamEquiv (generic_meets bg (cut_clauses (P := Q) bg sep) (sub n) hg).stream
        Generic Z₁ (trace P c o G) ∧
        (∀ q, w ∈ test q ↔ q ∈ trace P c o G) ∧
        ∀ τ ∈ M, ∀ i, read τ w i = true ↔ digit i ∈ val Z₁ (trace P c o G) τ := by
  obtain ⟨t,k,mt,mk,reader⟩ := stage_reading (P := P) c o B H n
  refine ⟨t,k,mt,mk,?_⟩
  intro W Q X d f bg sep sub up p r m hr e G hg hp
  have ht := trace_generic (P := P) (c := c) (o := o) (sub n) bg sep sub up m hg hp hr e
  have t' := reader _ ht
  dsimp only at t' ⊢
  rw [trace_stream B H n bg (cut_clauses (P := Q) bg sep) (sub n) hg ht] at t'
  exact ⟨ht,t'⟩

variable {A : Assigned P} {B : ModelsGround M} {U : SequenceFragment M} {V : ModelsRead M}
variable {hc : carrier number (stock A B U V) ∈ M} {ho : order number (stock A B U V) ∈ M}

theorem trace_continuous (sep : Separates M) (bg : ModelsGround W) (outer : Separates W)
    (sub : M ⊆ W) (up : (stock A B U V).pool ⊆ U'.pool) {p r : R}
    (m : Master M (stock A B U V) p) (hr : r ∈ (stock A B U V).pool)
    (e : p.Ext r) (hg : Generic (poset number Q d f) G) (hp : p ∈ liftFilter G) :
    let J := trace P hc ho G
    let z := (generic_meets bg (cut_clauses (P := Q) bg outer) (sub U.omega_mem) hg).stream
    Generic (poset number P hc ho) J ∧ (⟨_,in_carrier number hr⟩ ∈ J) ∧
    (∀ q : R, q ∈ (stock A B U V).pool → ∀ y, q.Codes (codeEquiv.symm y) →
      (q ∈ liftFilter J ↔ IU13B.Reads (codeEquiv.symm y) z)) ∧
    (∀ x, tape x ∈ M → ∃ j, x ∈ K z j ∧ Continuous (h z j) ∧ h z j x = IU13B.g z x) ∧
    (∀ D : Set (C × C),
      (∀ v : C → C, Continuous v → MeasurableSet {x | (x,v x) ∈ D}) →
      ∃ Y : Set C, MeasurableSet Y ∧ ∀ x, tape x ∈ M → (x ∈ Y ↔ (x,IU13B.g z x) ∈ D)) ∧
    (∀ D : Set (ℝ × ℝ),
      (∀ v : ℝ → ℝ, Continuous v → MeasurableSet {x | (x,v x) ∈ D}) →
      ∀ i, ∃ Y : Set C, MeasurableSet Y ∧ ∀ x, tape x ∈ M →
        (x ∈ Y ↔ (x,IU13B.g z x) ∈ Line.realPull D i)) := by
  have n := sub U.omega_mem
  have H := cut_clauses (P := P) B sep
  have L := cut_clauses (P := Q) bg outer
  have ht := trace_generic (P := P) (c := hc) (o := ho) n bg outer sub up m hg hp hr e
  have l := generic_meets B H U.omega_mem ht
  have eq := trace_stream B H U.omega_mem bg L n hg ht
  obtain ⟨u,_⟩ := (project_generic H ht).nonempty
  have old (x : C) (hx : tape x ∈ M) := (old_iff P A B U V u x).mp hx
  dsimp only
  rw [← eq]
  refine ⟨ht,(trace_iff hr).mpr ((generic_meets bg L n hg).up hp (up hr) e),?_,?_,?_,?_⟩
  · intro q hq y k
    rw [k.reads,l.member_iff hq]
  · intro x hx
    obtain ⟨j,v,a⟩ := l.cover (old x hx)
    exact ⟨j,v,h_continuous _ _,a⟩
  · intro D t
    obtain ⟨Y,my,r⟩ := l.cantor_trace D t
    exact ⟨_,my,fun x hx => r x (old x hx)⟩
  · intro D t i
    obtain ⟨Y,my,r⟩ := l.line_trace D t i
    exact ⟨_,my,fun x hx => r x (old x hx)⟩

end IU13B.Outer
