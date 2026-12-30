import RelayInclusionFiniteImageNative
import RelayInclusionAttemptReflectionNative
import RelayCompleteAttemptTreeNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V M : ZFCModel.{0}}

private theorem actual_enum_prefix {n X A q : V.obj}
    (nw : V.mem n V.omega) (qm : V.Map q V.omega X) (bd : V.sub X A) :
    ∃ a, V.Map a n A ∧ ∀ k x, V.atPair a k x ↔ V.mem k n ∧ V.atPair q k x := by
  obtain ⟨a,r⟩ := V.relate n A (V.env q) (fun z => V.atPair (z 2) (z 0) (z 1)) (by sets16410)
  change V.Rel n A a (V.atPair q) at r
  obtain ⟨am,_⟩ := r.map (by
    intro k kn
    have v := qm.2 _ (V.omega_ord.1 _ nw _ kn)
    exact ⟨_,bd _ v.1,v.2,fun _ _ h => (map_at qm h).symm⟩)
  refine ⟨a,am,?_⟩
  intro k x
  constructor
  · intro kx
    have d := pair_domain am kx
    exact ⟨d.1,(r.2 _ _ d.1 d.2).mp kx⟩
  · rintro ⟨kn,kx⟩
    exact (r.2 _ _ kn (bd _ (pair_domain qm kx).2)).mpr kx

/-- A row is an old graph because its entire domain is the image of an
old initial segment. Repetitions in the enumeration are allowed. -/
theorem actual_inclusion_attempt_row {X A q n Q B : V.obj} {D σ : M.obj}
    (e : Inclusion V M) (nw : V.mem n V.omega)
    (qm : V.Map q V.omega X) (bd : V.sub X A) (prod : V.Product A Q B)
    (dom : AttemptPrefixDomain M (e.j q) (e.j n) D)
    (atom : AttemptAtomic M σ D (e.j Q)) : M.mem σ (e.j (V.power B)) := by
  obtain ⟨a,am,ar⟩ := actual_enum_prefix nw qm bd
  have seen x : (∃ k, M.atPair (e.j a) k x) ↔ M.mem x D := by
    rw [dom]
    constructor
    · rintro ⟨k,kx⟩
      obtain ⟨l,y,rfl,rfl,ly⟩ := actual_inclusion_graph_entry e kx
      have h := (ar _ _).mp ly
      exact ⟨_,(e.mem _ _).mpr h.1,(e.graph _ _ _).mpr h.2⟩
    · rintro ⟨k,kn,kx⟩
      obtain ⟨l,y,rfl,rfl,ly⟩ := actual_inclusion_graph_entry e kx
      exact ⟨_,(e.graph _ _ _).mpr ((ar _ _).mpr ⟨(e.mem _ _).mp kn,ly⟩)⟩
  have sm := atom.1.map
  obtain ⟨g,rfl⟩ := actual_inclusion_finite_image (g := σ) (Y := Q) e nw am (by
    intro t ts
    obtain ⟨x,y,_,yq,eq⟩ := atom.1.1 _ ts
    exact ⟨x,y,eq,yq⟩) (by
    intro x
    rw [seen]
    exact ⟨fun h => ⟨_,(sm.2 _ h).2⟩,fun ⟨_,xy⟩ => (pair_domain sm xy).1⟩)
    (fun _ _ _ xy xz => (map_at sm xy).symm.trans (map_at sm xz))
  apply (e.mem _ _).mpr
  apply (V.laws.power_spec _ _).mpr
  intro t tg
  obtain ⟨x,y,xd,yq,eq⟩ := atom.1.1 _ ((e.mem _ _).mpr tg)
  obtain ⟨k,kx⟩ := (seen _).mpr xd
  have xa := (pair_domain (lift_map e am) kx).2
  exact (e.mem _ _).mp ((lift_product e prod _).mpr ⟨x,y,xa,yq,eq⟩)

/-- No new finite attempts on the included parameters. The path, each
finite row and finally the graph of rows are recovered inside V. -/
theorem actual_inclusion_old_attempt {L O E J π Q A : V.obj} {t : M.obj}
    (e : Inclusion V M)
    (em : ∀ i, V.mem i V.omega → ∃ q, V.atPair E i q ∧ V.Map q V.omega (V.app L i))
    (ef : ∀ i a b, V.atPair E i a → V.atPair E i b → a = b)
    (bd : ∀ i, V.mem i V.omega → V.sub (V.app L i) A)
    (node : ActualAttemptNode M M.omega M.empty (e.j O) (e.j E) (e.j J) (e.j π) (e.j Q) t) :
    ∃ t₀, e.j t₀ = t ∧ ActualAttemptNode V V.omega V.empty O E J π Q t₀ := by
  rw [← e.natural,← e.zero] at node
  have old := node
  obtain ⟨n,p,g,a,enc,rfl,nw,_,pg,_,_,rows,uniq,shape,atoms,_,_⟩ := node
  obtain ⟨m,mw,rfl⟩ := (e.members _ _).mp nw
  obtain ⟨p₀,pm,rfl⟩ := actual_inclusion_tuple e mw pg.map
  obtain ⟨B,prod⟩ := V.cartesian A Q
  have bounded z (zg : M.mem z g) :
      ∃ i σ, z = M.ordered i σ ∧ M.mem σ (e.j (V.power B)) := by
    obtain ⟨i,σ,rfl⟩ := shape _ zg
    obtain ⟨k,ki⟩ := (rows _).mpr ⟨σ,zg⟩
    have iw := (pair_domain pg.map ki).2
    obtain ⟨q,D,iq,dom,atom⟩ := atoms _ _ zg
    obtain ⟨b,c,rfl,rfl,bc⟩ := actual_inclusion_graph_entry e iq
    have bw := (e.mem _ _).mp iw
    obtain ⟨q',bq,qm⟩ := em _ bw
    obtain rfl := ef _ _ _ bc bq
    exact ⟨_,_,rfl,actual_inclusion_attempt_row e mw qm (bd _ bw) prod dom atom⟩
  obtain ⟨g₀,rfl⟩ := actual_inclusion_finite_image e mw pm bounded rows uniq
  have eq : e.j (V.ordered m (V.ordered p₀ g₀)) = t := by
    rw [e.ordered,e.ordered,enc]
  rw [← eq] at old
  exact ⟨_,eq,actual_inclusion_attempt_node e old⟩

end IU13B2.Dyadic.InternalTree.Loom
