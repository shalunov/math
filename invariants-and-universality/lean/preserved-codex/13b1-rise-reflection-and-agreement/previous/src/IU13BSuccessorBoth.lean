import IU13BSuccessorTrace

namespace IU13B.ModelBT.Wadge.Rank.Successor
open IU16410 IU16410.ZFCModel IU11121.Forcing Line.Lz Line.Dyad
open IU13B2.Dyadic IU13B1.Large
variable {M E : ZFCModel.{0}} {P V T X p q x y i j A B α β : M.obj} {G : Set M.obj}
set_option maxHeartbeats 1600000

variable {r s k l n u v w a b c h H K Z : M.obj}

open IU16410.ZFCModel.Bank13B2 Projective
variable {D : Stock M} {f t J : M.obj} {m : M.Map f (C M) (C M)}
  {e : Inclusion M E} {R Z₁ : E.obj}

open Line.Intervals
theorem both (stage : ∀ P, Prescriptions M P → Captured M P) :
    ∃ (L : Line M) (T C₀ t B I r W : M.obj), L.Valid ∧
      (∀ U, M.mem U T ↔ CantorOpen M U) ∧ Generated M (C M) T C₀ ∧
      (∀ U, M.mem U t ↔ L.Open U) ∧ Generated M L.X t B ∧
      Segment M L.X L.order L.z L.o I ∧ Subspace M I t r ∧ Generated M I r W ∧
      Agreement M (C M) T ∧ Agreement M I r := by
  obtain ⟨L,h⟩ := Line.Cuts.line M
  obtain ⟨T,C₀,u,v⟩ := cantor_events M
  obtain ⟨t,B,a,b⟩ := line_events M L
  obtain ⟨I,d⟩ := segment L L.z L.o
  obtain ⟨r,W,z,w⟩ := subspace (M := M) I t
  exact ⟨L,T,C₀,t,B,I,r,W,h,u,v,a,b,d,z,w,(cover u stage).both u h a d z⟩

theorem free_first (hp : Valid M p) :
    ∃ D, M.AtMost D M.omega ∧ M.sub D (C M) ∧
      (∀ x, M.mem x D ↔ Has M p x) ∧ Short.Free (pres M) (unionName M) p D := by
  obtain ⟨D,h,d⟩ := hp.2.2.1
  refine ⟨D,h,?_,d,?_⟩
  · intro x hx
    obtain ⟨_,m⟩ := (d _).mp hx
    exact (inputs hp m).1
  intro x y hx hy nx
  obtain ⟨t,r,u⟩ := single hp hx hy (fun q => nx ((d _).mpr q))
  exact ⟨t,r,fun _ g v => (f_bit g x y).mpr ⟨t,v,u⟩⟩

/-- On the actual first extension this is the Borel trace property
of any pulled-back continuous-test set. The quantifier on graphs
is over all assignments in that first generic, simultaneously. -/
theorem trace_above (g : Generic (IU13B2.Dyadic.first M) G)
    {N : M.obj} (a : EdgeName D N) {Y : Set (Ext g).obj}
    (h : Generic (successor D g) Y)
    (i : Inclusion (IU11121.Extension.extension (secondPresentation D a g) h) E)
    {t b A : E.obj} (top : ∀ U, E.mem U t ↔ CantorOpen E U) (sigma : Generated E (C E) t b)
    (tr : Traces E t b A) :
    let e := through g (later (secondPresentation D a g) h i)
    ∃ W, E.mem W b ∧ ∀ x y, (Ext g).atPair (F g) (ck g x) (ck g y) →
      (E.mem (e.j x) W ↔ E.atPair A (e.j x) (e.j y)) :=
  real_trace g _ h (later_present (secondPresentation D a g) h i) top sigma tr

end IU13B.ModelBT.Wadge.Rank.Successor
