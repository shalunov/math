import IU1643Atomic

namespace InvariantsUniversality.FixedMoving.Iteration
open Cardinal Order InvariantsUniversality.MissingColors
noncomputable section
open scoped Classical

open FOL IUActualGroundForcing IUActualGroundForcing.Membership
variable {D : Book} {M : Set V} {G : Set P} (g : Ground D M G)

/-- The row index now ranges over an arbitrary set X, which can be much
larger than the set of conditions. The column still ranges over C. -/
def rows (x c o f b z : Tm) : Fm :=
  Eb x fun a => Eb c fun q => IUActualGroundForcing.Membership.both (equal z (pack a q))
    (E fun w => IUActualGroundForcing.Membership.both (member (pack a w) f) (forcesMem c o q w b))

def rowSchema : Formula :=
  (IUActualGroundForcing.Membership.A fun s => IUActualGroundForcing.Membership.A fun x => IUActualGroundForcing.Membership.A fun c =>
    IUActualGroundForcing.Membership.A fun o => IUActualGroundForcing.Membership.A fun f => IUActualGroundForcing.Membership.A fun b =>
      separate s (rows x c o f b)) 0

def Row (W X C O F τ z : V) :=
  ∃ x ∈ X, ∃ q ∈ C, z = ZFSet.pair x q ∧
    ∃ w ∈ W, ZFSet.pair x w ∈ F ∧ DecisionFormula.Member W C O q w τ

set_option maxHeartbeats 2000000 in
theorem row_separation : ∀ s ∈ world g, ∀ x ∈ world g, ∀ c ∈ world g, ∀ o ∈ world g,
    ∀ f ∈ world g, ∀ b ∈ world g, DecisionFormula.Separate (world g) s (Row (world g) x c o f b) := by
  have a : ambient [] rowSchema := fun s x c o f b =>
    sepV s fun z => ambient [z,∅,b,f,o,c,x,s]
      (rows (bound 1) (bound 2) (bound 3) (bound 4) (bound 5) (bound 7) 8)
  exact (transfer g rowSchema (l := []) (by simp [elem])).mpr a

theorem ground_rows {X τ : V} (hx : X ∈ world g) (ht : τ ∈ world g) :
    ∃ R ∈ world g, ∀ x ∈ X, ∀ p : (internal g).Conditions,
      ZFSet.pair x p.val ∈ R ↔ AtomicForcesMem (internal g) p (checkName (internal g) x) τ := by
  let J := internal g
  have B := (checked_fragment g).decisionFragment J
  obtain ⟨F,hF,hc⟩ := checkGraph J B.toCheckFragment hx
  have corr := CheckFormula.correct J B.toGroundBase hc.1
  have graph := (CheckFormula.entry J corr (CheckFormula.canonical J B.toGroundBase hc)).2.2
  have hp := B.prod hx J.carrier_mem
  obtain ⟨R,hR,e⟩ := row_separation g _ hp X hx _ J.carrier_mem _ J.order_mem _ hF _ ht
  refine ⟨R,hR,fun x a p => ?_⟩
  have hmem := ZFSet.pair_mem_prod.mpr ⟨a,p.property⟩
  rw [e _ (world_down g hp hmem)]
  have hcheck := (CheckFormula.entry J corr (graph x a)).2.1
  constructor
  · rintro ⟨_,y,_,q,_,eq,w,_,u,v⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp eq
    have ew := CheckFormula.value_eq J B.toGroundBase hc.1 u
    subst w
    exact (DecisionFormula.member_iff J B.toEqFragment p hcheck ht).mp v
  · intro v
    exact ⟨hmem,x,a,_,p.property,rfl,_,hcheck,graph x a,
      (DecisionFormula.member_iff J B.toEqFragment p hcheck ht).mpr v⟩

/-- Every set in the actual transitive extension, restricted to a
ground domain of any size, is read by one ground-coded relation. -/
theorem extension_graphs {X Z : V} (hx : X ∈ M) (hz : Z ∈ extensionM g) :
    ∃ R ∈ M, ∀ u ∈ M, u ∈ X → (πM M u ∈ Z ↔ Holds G R u) := by
  obtain ⟨τ,ht,_,rfl⟩ := (mem_extension _ _ _).mp hz
  obtain ⟨T,hT,e⟩ := ground_rows g (π_world g hx) ht
  obtain ⟨R,hR,rfl⟩ := (mem_world g _).mp hT
  refine ⟨R,hR,fun u hu ux => ?_⟩
  have a := (π_mem g hu _).mpr ux
  have b := checkName_mem (internal g) ((checked_fragment g).checkFragment (internal g)) (π_world g hu)
  have iff' := atomic_truth g b ht
  rw [val_checkName _ _ (genericM g).nonempty] at iff'
  rw [iff']
  constructor
  · rintro ⟨p,hp,w⟩
    obtain ⟨q,hq,rfl⟩ := represent p
    refine ⟨q,(filter_iff g hq).mp hp,?_⟩
    apply (π_mem g (pair_in g hu hq) R).mp
    rw [π_pair g hu hq]
    exact (e _ a (cond q hq)).mpr w
  · rintro ⟨p,hp,w⟩
    have h := g.generic.sub hp
    refine ⟨_,(filter_iff g h).mpr hp,(e _ a (cond p h)).mp ?_⟩
    have r := (π_mem g (pair_in g hu h) R).mpr w
    rw [π_pair g hu h] at r
    exact r

end
end InvariantsUniversality.FixedMoving.Iteration
