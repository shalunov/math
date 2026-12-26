import IU862NativeCompactSections

/-! Fixed compact-section measure and product identity, obtained by
lifting finite grid identities through exact decreasing continuity. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000

def Values (M : Model.{u}) (f G : M.obj) :=
  InternalGraph M M.omega (fun i => read M f (read M G i))

theorem values_read (f G : M.obj) (i : N M) :
    read M (Values M f G) i.v = read M f (read M G i.v) :=
  at_read (internal_graph_spec ((V.const f).rd ((V.const G).rd (V.root M)))) i.ok

def EvalValues (M : Model.{u}) (G x : M.obj) :=
  InternalGraph M M.omega (fun i => read M (read M G i) x)

theorem evalValues_read (G x : M.obj) (i : N M) :
    read M (EvalValues M G x) i.v = read M (read M G i.v) x :=
  at_read (internal_graph_spec (((V.const G).rd (V.root M)).rd (V.const x))) i.ok

/-- Inclusion is the order on lower rational cuts. State the limit
as greatest lower bound in the actual cut carrier. The literal
intersection of open lower cuts would be false at a rational limit. -/
def CutInf (M : Model.{u}) (Cuts G c : M.obj) :=
  M.mem c Cuts ∧ (∀ i : N M, M.sub c (read M G i.v)) ∧
  ∀ a, M.mem a Cuts → (∀ i : N M, M.sub a (read M G i.v)) → M.sub a c

theorem cutInf_unique {Cuts G a b : M.obj} (u : CutInf M Cuts G a) (v : CutInf M Cuts G b) :
    a = b :=
  M.ext _ _ fun x => ⟨v.2.2 _ u.1 u.2.1 x,u.2.2 _ v.1 v.2.1 x⟩

theorem cutInf_congr {Cuts G H c : M.obj} (eq : ∀ i : N M, read M G i.v = read M H i.v) :
    CutInf M Cuts G c ↔ CutInf M Cuts H c := by
  unfold CutInf
  simp only [eq]

def Decreasing (M : Model.{u}) (G : M.obj) :=
  ∀ i j : N M, i ≤ j → M.sub (read M G j.v) (read M G i.v)

def CutMonotone (M : Model.{u}) (Borel μ : M.obj) :=
  ∀ A B, M.mem A Borel → M.mem B Borel → M.sub A B → M.sub (read M μ A) (read M μ B)

def MeasureAbove (M : Model.{u}) (Borel Cuts μ : M.obj) :=
  ∀ G A, Maps M M.omega Borel G → M.mem A Borel → Decreasing M G →
    (∀ x, M.mem x A ↔ ∀ i : N M, M.mem x (read M G i.v)) →
    CutInf M Cuts (Values M μ G) (read M μ A)

theorem maps_on_omega {G Y : M.obj}
    (b : GraphOn M M.omega G (fun i => read M G i))
    (h : ∀ i : N M, M.mem (read M G i.v) Y) : Maps M M.omega Y G :=
  ⟨b,fun i hi => h ⟨i,hi⟩⟩

theorem fixed_section_measure_limit {K O p Borel Cuts ν : M.obj} {n : N M}
    (closed : CodedClosedRows M K O) (sub : M.sub K (RawSpace M M.omega))
    (law : MeasureAbove M Borel Cuts ν)
    (event : M.mem (Section M n p K) Borel)
    (hulls : ∀ k : N M, M.mem (Section M n p (GridHull M K k)) Borel) :
    CutInf M Cuts (Values M ν (ApproxSectionBank M n p K)) (read M ν (Section M n p K)) := by
  refine law _ _ ?_ event (fun _ _ => approxSectionBank_decreasing n p K) ?_
  · have g : GraphOn M M.omega (ApproxSectionBank M n p K)
      (fun i => Section M n p (GridHull M K (asN M i))) :=
        internal_graph_spec (vSection (Num.const n) (V.const p)
          (vGridHull K (Num.norm (V.root M))))
    apply maps_of_graph g
    exact fun i _ => hulls (asN M i)
  · intro t
    simp only [approxSectionBank_read]
    exact section_of_intersection closed sub t

theorem grid_measure_limit {K O Borel Cuts μ : M.obj}
    (closed : CodedClosedRows M K O) (sub : M.sub K (RawSpace M M.omega))
    (law : MeasureAbove M Borel Cuts μ)
    (event : M.mem K Borel) (hulls : ∀ k : N M, M.mem (GridHull M K k) Borel) :
    CutInf M Cuts (Values M μ (GridHullBank M K)) (read M μ K) := by
  refine law _ _ ?_ event ?_ ?_
  · have g : GraphOn M M.omega (GridHullBank M K) (fun i => GridHull M K (asN M i)) :=
      internal_graph_spec (vGridHull K (Num.norm (V.root M)))
    exact maps_of_graph g (fun i _ => hulls (asN M i))
  · intro i j h
    rw [gridHullBank_read,gridHullBank_read]
    exact gridHull_decreasing K h
  · intro t
    simp only [gridHullBank_read]
    exact gridHull_intersection closed sub t

def SectionMass (M : Model.{u}) (n : N M) (ν K : M.obj) :=
  InternalGraph M (RawSpace M n.v) (fun p => read M ν (Section M n p K))

theorem sectionMass_graph (n : N M) (ν K : M.obj) :
    GraphOn M (RawSpace M n.v) (SectionMass M n ν K) (fun p => read M ν (Section M n p K)) :=
  internal_graph_spec ((V.const ν).rd (vSection (Num.const n) (V.root M) (V.const K)))

theorem sectionMass_read (n : N M) (ν K p : M.obj) (hp : M.mem p (RawSpace M n.v)) :
    read M (SectionMass M n ν K) p = read M ν (Section M n p K) :=
  at_read (sectionMass_graph n ν K) hp

theorem vSectionMass (n : N M) (ν : M.obj) {K : Γ → M.obj} (dK : V A K) :
    V A (fun t => SectionMass M n ν (K t)) := by
  apply V.spec (r:=fun t S => GraphOn M (RawSpace M n.v) S
    (fun p => read M ν (Section M n p (K t))))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let p := V.last A.up.up
    exact (p.mem (V.const _)).and ((V.last A.up).up.eq
      (p.ord ((V.const ν).rd (vSection (Num.const n) p dK.up.up.up))))
  · exact fun a S => ⟨fun h => M.ext _ _ fun z => (h z).trans (sectionMass_graph n ν _ z).symm,
      by rintro rfl; exact sectionMass_graph n ν _⟩

def ApproxMassBank (M : Model.{u}) (n : N M) (ν K : M.obj) :=
  InternalGraph M M.omega (fun i => SectionMass M n ν (GridHull M K (asN M i)))

theorem approxMassBank_read (n : N M) (ν K : M.obj) (k : N M) :
    read M (ApproxMassBank M n ν K) k.v = SectionMass M n ν (GridHull M K k) := by
  have g : GraphOn M M.omega (ApproxMassBank M n ν K)
      (fun i => SectionMass M n ν (GridHull M K (asN M i))) :=
    internal_graph_spec (vSectionMass n ν (vGridHull K (Num.norm (V.root M))))
  rw [at_read g k.ok,asN_v]

def PointwiseDecreasing (M : Model.{u}) (X G : M.obj) :=
  ∀ i j : N M, i ≤ j → ∀ x, M.mem x X →
    M.sub (read M (read M G j.v) x) (read M (read M G i.v) x)

def IntegralAbove (M : Model.{u}) (X Functions Cuts J : M.obj) :=
  ∀ G f, Maps M M.omega Functions G → M.mem f Functions →
    PointwiseDecreasing M X G →
    (∀ x, M.mem x X → CutInf M Cuts (EvalValues M G x) (read M f x)) →
    CutInf M Cuts (Values M J G) (read M J f)

/-- Product identity for the actual compact coded event. Only the
finite clopen identities and continuity from above are inputs.
This does not posit an integral identity for the compact event. -/
theorem compact_product_identity {K O Borel Tail Functions Cuts μ ν J : M.obj} (n : N M)
    (closed : CodedClosedRows M K O) (sub : M.sub K (RawSpace M M.omega))
    (productAbove : MeasureAbove M Borel Cuts μ)
    (tailAbove : MeasureAbove M Tail Cuts ν) (tailMono : CutMonotone M Tail ν)
    (integralAbove : IntegralAbove M (RawSpace M n.v) Functions Cuts J)
    (event : M.mem K Borel)
    (hulls : ∀ k : N M, M.mem (GridHull M K k) Borel)
    (sectionMem : ∀ p, M.mem p (RawSpace M n.v) → M.mem (Section M n p K) Tail)
    (sectionHull : ∀ k : N M, ∀ p, M.mem p (RawSpace M n.v) →
      M.mem (Section M n p (GridHull M K k)) Tail)
    (sectionFunc : M.mem (SectionMass M n ν K) Functions)
    (hullFunc : ∀ k : N M, M.mem (SectionMass M n ν (GridHull M K k)) Functions)
    (finite : ∀ k : N M, read M μ (GridHull M K k) =
      read M J (SectionMass M n ν (GridHull M K k))) :
    read M μ K = read M J (SectionMass M n ν K) := by
  let G := ApproxMassBank M n ν K
  have gg : GraphOn M M.omega G (fun i => SectionMass M n ν (GridHull M K (asN M i))) :=
    internal_graph_spec (vSectionMass n ν (vGridHull K (Num.norm (V.root M))))
  have gm := maps_of_graph gg (fun i _ => hullFunc (asN M i))
  have down : PointwiseDecreasing M (RawSpace M n.v) G := by
    intro i j le p hp
    change M.sub (read M (read M (ApproxMassBank M n ν K) j.v) p)
      (read M (read M (ApproxMassBank M n ν K) i.v) p)
    rw [approxMassBank_read,approxMassBank_read,sectionMass_read _ _ _ _ hp,sectionMass_read _ _ _ _ hp]
    apply tailMono _ _ (sectionHull j p hp) (sectionHull i p hp)
    intro t h
    rw [section_spec] at h ⊢
    exact ⟨h.1,gridHull_decreasing K le _ h.2⟩
  have point (p : M.obj) (hp : M.mem p (RawSpace M n.v)) :
      CutInf M Cuts (EvalValues M G p) (read M (SectionMass M n ν K) p) := by
    rw [sectionMass_read _ _ _ _ hp]
    apply (cutInf_congr ?_).2 (fixed_section_measure_limit closed sub tailAbove (sectionMem p hp)
      (fun k => sectionHull k p hp))
    intro k
    rw [evalValues_read,values_read,approxSectionBank_read]
    change read M (read M (ApproxMassBank M n ν K) k.v) p = _
    rw [approxMassBank_read,sectionMass_read _ _ _ _ hp]
  have upper := integralAbove G _ gm sectionFunc down point
  have lower := grid_measure_limit closed sub productAbove event hulls
  have e (k : N M) : read M (Values M μ (GridHullBank M K)) k.v = read M (Values M J G) k.v := by
    rw [values_read,values_read,gridHullBank_read]
    change _ = read M J (read M (ApproxMassBank M n ν K) k.v)
    rw [approxMassBank_read,finite]
  exact cutInf_unique ((cutInf_congr e).mp lower) upper

end IU862.Native.Iteration.Raw
end
