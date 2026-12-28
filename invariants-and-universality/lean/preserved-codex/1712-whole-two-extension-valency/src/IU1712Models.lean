import IU1712TablesRead
/-! The ordinary models and the two families of actual ground operations.
The products and their filters are parameters of the *conclusion*. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace IU1712.Pairing
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
open MixedBV.Ground.Relative.Native Signed Fusion Uniform
variable {M D L V S T E J J₀ J₁ a r s v O : ZFSet.{u}}
variable {P Q : InternalForcing M} {G : Set P.Conditions} {H : Set Q.Conditions}

/-- The literal display forced at a condition, using check names for
the index ordinal, the common sequence, and the selected successor set. -/
def AtCondition (B : GroundZF M) (d : D ∈ M) (b : V ∈ M) (e : J ∈ M)
    (P : InternalForcing M) (p : P.Conditions) :=
  Force P p (Relative.triple (Code.old B P d) (Code.old B P b) (Code.old B P e))
    (displayCode (ground_space P B))

def DenseDisplay (B : GroundZF M) (d : D ∈ M) (b : V ∈ M) (e : J ∈ M)
    (P : InternalForcing M) :=
  ¬ Forbidden B P Set.univ ∧
    ∀ p : P.Conditions, ∃ q : P.Conditions, P.le q p ∧ AtCondition B d b e P q

/-- Exact semantics of a selected product. Includes a new subset at
each coordinate and the unchanged ordinals, not just a spectrum. -/
def Realized (B : GroundZF M) (h : Hyp M D L) (b : V ∈ M)
    (j : Table M D L V S T E J) (O : ZFSet.{u})
    (P : InternalForcing M) (G : Set P.Conditions) :=
  Generic P G ∧
    let N := extension P G
    M ⊆ N ∧ (∃ x ∈ N, x ∉ M) ∧
    (∀ i ∈ D, ∀ n t e, Labels L V T E i n t e → ∃ x ∈ N, Sub x n ∧ x ∉ M) ∧
    Space N ∧ GroundBase N ∧ (∀ X ∈ N, Indexed N X) ∧ Collect.CollectionZF N ∧ O ∈ N ∧
    (∀ x, OrdinalSet x → (x ∈ N ↔ x ∈ M)) ∧
    Preserves M N ∧ ¬ Forbidden B P G ∧ Singular N L ∧ Cof N L D ∧
    Scale N D L V ∧ Table N D L V S T E J ∧ Display N D V J ∧
    (∃ p ∈ G, AtCondition B h.index b j.selected.1 P p) ∧
    (∀ r ∈ N, Relative.Infinite N r → InfinitePart N D V J r {∅}) ∧
    (∀ r ∈ N, Singular N r → SingularPart N J r {∅})

structure GraphOperations (B : GroundZF M) (P : InternalForcing M)
    (G : Set P.Conditions) (L v : ZFSet.{u}) : Prop where
  ordinary : Operations B P G .ordinary L {∅}
  forest : Operations B P G .forest L {∅}
  valency : Operations B P G .valency L v
  bipartite : Operations B P G .bipartite L v

theorem graph_operations {B : GroundZF M} (z : Collect.CollectionZF M) (ac : ∀ X ∈ M, Indexed M X)
    (g : Generic P G) (one : ({∅} : ZFSet.{u}) ∈ M) (m : VerifiedAt B P G a D L V s v) :
    GraphOperations B P G L v :=
  ⟨operate z ac g one m.ordinary,operate z ac g one m.forest,
    operate z ac g one m.valency,operate z ac g one m.bipartite⟩

/-- Every clause about both models, including exact same-cardinal agreement. -/
def Joint (B : GroundZF M) (h : Hyp M D L) (b : V ∈ M)
    (left : Table M D L V ∅ T E J₀) (right : Table M D L V D T E J₁)
    (a O : ZFSet.{u}) (P Q : InternalForcing M) (G : Set P.Conditions) (H : Set Q.Conditions) :=
  Realized B h b left O P G ∧ Realized B h b right O Q H ∧
  ∃ s ∈ M, Comparison B P Q G H a D L V s ∧
    GraphOperations B P G L {∅} ∧ GraphOperations B Q H L s

theorem joint_of_realized {B : GroundZF M} (z : Collect.CollectionZF M)
    (ac : ∀ X ∈ M, Indexed M X) (ht : Height M) {h : Hyp M D L} {b : V ∈ M}
    {left : Table M D L V ∅ T E J₀} {right : Table M D L V D T E J₁}
    (idx : AlephAt M a L) (al : a ∈ L) (one : ({∅} : ZFSet.{u}) ∈ L) (inf : ¬ FiniteOrdinal D)
    (l : Realized B h b left O P G) (r : Realized B h b right O Q H) :
    Joint B h b left right a O P Q G H := by
  refine ⟨l,r,?_⟩
  obtain ⟨g,inc,_,_,_,_,_,_,_,_,p,_,sg,_,lv,lj,_,_,ip,sp⟩ := l
  obtain ⟨k,sub,_,_,_,_,_,_,_,_,q,_,sk,_,rv,rj,_,_,iq,sq⟩ := r
  obtain ⟨s,sm,m⟩ := compare B ht h idx al one inf g k p q lv rv lj rj ip iq
    (sp _ (inc h.bound) sg) (sq _ (sub h.bound) sk)
  have om := P.down h.bound one
  exact ⟨_,sm,m,graph_operations z ac g om m.continued,graph_operations z ac k om m.stopped⟩

end IU1712.Pairing
end
