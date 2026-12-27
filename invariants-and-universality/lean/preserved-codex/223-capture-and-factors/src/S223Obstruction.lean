import S223Opposite
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Slice
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO

def GoodAt (G : M.obj) (E z y : Real M) :=
  ¬ IU821FO.AllOpen E z ∧ IU821FO.Rel G z y

/-- An analytic obstruction formulated only on actual Borel observations.
There is no output map, support, row law parameter, or Cone predicate
in these clauses. Every allowed pair of tags and internal machine code
fails on every matched pair on the two sides. -/
structure Obstruction (x : Real M) (n : N M) (G : M.obj) (C E : Real M) : Prop where
  positive : 0 < n
  borel : IU821FO.Borel G C
  small : IU821FO.Small E
  distinct : ∀ z y, GoodAt G E z y → ∀ i j, i < n → j < n →
    degree (stripe y i) = degree (stripe y j) → i = j
  invariant : ∀ z w y v, GoodAt G E z y → GoodAt G E w v →
    degree (join x z) = degree (join x w) →
    ∀ i, i < n → ∃ j, j < n ∧ degree (stripe y i) = degree (stripe v j)
  atomless : ∀ d, AE M (fun z => ∀ y, GoodAt G E z y →
    ∀ i, i < n → degree (stripe y i) ≠ d)
  paired : AE M (fun z => ∃ y v, GoodAt G E z y ∧ GoodAt G E (opposite z) v ∧
    ∀ i, i < n → ∃ j, j < n ∧ degree (stripe y i) = degree (stripe v j))
  failure : ∀ z y v, GoodAt G E z y → GoodAt G E (opposite z) v →
    ∀ i j, i < n → j < n → degree (stripe y i) = degree (stripe v j) →
      ∀ (t u : N M) (code : M.obj),
      ¬ Evaluates (bit (join (record y i t) (record v j u))) code (bit x)

def Obstructed (M : Model.{u}) :=
  ∃ x : Real M, ∃ n G C E, Obstruction x n G C E

theorem obstruction_with_size (ad : AD M) (h : unary M H) (x : Real M)
    (q : Diffuse H x) (v : ¬ Above H x) :
    ∃ n G C E, Obstruction x n G C E ∧
      AE M (fun z => card M (out (pruneBase x H) x z) = n) := by
  obtain ⟨n,p,s⟩ := positive_length ad h x v
  obtain ⟨G,C,E,b,e,l⟩ := localize ad (pruned h x) x s
  have member (z y) (u : GoodAt G E z y) (i) (hi : i < n) :
      M.mem (degree (stripe y i)) (out (pruneBase x H) x z) :=
    ((l z y u.1 u.2).1 _).mpr ⟨i,hi,rfl⟩
  have inv (z w y a) (u : GoodAt G E z y) (t : GoodAt G E w a)
      (eq : degree (join x z) = degree (join x w)) (i) (hi : i < n) :
      ∃ j, j < n ∧ degree (stripe y i) = degree (stripe a j) := by
    have m := member _ _ u i hi
    unfold out at m
    rw [eq] at m
    obtain ⟨j,hj,r⟩ := ((l _ _ t.1 t.2).1 _).mp m
    exact ⟨j,hj,r.symm⟩
  refine ⟨n,G,C,E,?_,s⟩
  refine ⟨p,b,e,fun z y u => (l z y u.1 u.2).2,inv,?_,?_,?_⟩
  · intro d
    apply (q d).imp
    intro z hz y u i hi eq
    have m := ((pruning _ _ _ _).mp (member _ _ u i hi)).1
    rw [eq] at m
    exact hz m
  · have a := outside_small ad e
    apply (a.both (other_ae a)).imp
    rintro z ⟨u,t⟩
    obtain ⟨y,r⟩ := b.2.1 z
    obtain ⟨w,k⟩ := b.2.1 (opposite z)
    exact ⟨y,w,⟨u,r⟩,⟨t,k⟩,inv _ _ _ _ ⟨u,r⟩ ⟨t,k⟩ (jcong rfl (other_degree z).symm)⟩
  intro z y w u _ i j hi _ eq t a code run
  exact ((pruning _ _ _ _).mp (member _ _ u i hi)).2 ⟨_,rfl,decode_pair eq run⟩

theorem obstruction (ad : AD M) (h : unary M H) (x : Real M)
    (q : Diffuse H x) (v : ¬ Above H x) :
    ∃ n G C E, Obstruction x n G C E := by
  obtain ⟨n,G,C,E,o,_⟩ := obstruction_with_size ad h x q v
  exact ⟨n,G,C,E,o⟩

end IU223FO.Slice
