import InternalDelta1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {N : ZFSet.{u}} (U : Space N) (inc : M ⊆ N)
    {X : ZFSet.{u}} {Q : InternalForcing M}

include B U inc in
theorem AddDelta.ccc (h : AddDelta N X Q) :
    ∀ D ∈ N, AntichainIn (inModel Q U inc) D → Below N D omega := by
  intro D m d
  by_contra l
  obtain ⟨A,am,s,b,_,_,_,_,_,_,_,_,f⟩ := h D m d.1 l
  have unique (x y) (i : x ∈ A) (j : y ∈ A) : x = y := by
    let p : Q.Conditions := ⟨x,d.1 (s i)⟩
    let q : Q.Conditions := ⟨y,d.1 (s j)⟩
    suffices p = q from congrArg Subtype.val this
    by_contra ne
    obtain ⟨_,_,z,u,v⟩ := f p q i j ne
    exact ne (d.2 p q (s i) (s j) z u v)
  have w := inc B.nat
  let F := relation A omega (fun _ n => n = ∅)
  have a := two w (U.down w omega_zero)
  have k := (a.cons w).cons am
  have fm : F ∈ N := relation_mem U am w a (by space_def U k)
  refine b ⟨F,fm,⟨fun _ t => (mem_sep.mp t).1,?_⟩,?_⟩
  · exact fun _ j => ⟨_,rel_mem.mpr ⟨j,omega_zero,rfl⟩,fun _ e => (rel_mem.mp e).2.2⟩
  exact fun x y _ i j => unique x y (rel_mem.mp i).1 (rel_mem.mp j).1

theorem no_collapse_on_same_model {R : InternalForcing M} {G : Set R.Conditions}
    {J K : ZFSet.{u}} (e : extension R G = N) (h : Next N J K) :
    NoCollapse R G K := by
  intro i j σ m n t
  exact h.2.1.2 i j ⟨_,e ▸ GroundName.mem (P := R) ⟨m,n⟩ G,t⟩

def ThreePreserved {M} (P : InternalForcing M) (G : Set P.Conditions)
    (a b c : ZFSet.{u}) :=
  NoCollapse P G a ∧ NoCollapse P G b ∧ NoCollapse P G c

theorem three_preserved {R : InternalForcing M} {G : Set R.Conditions}
    {a b c : ZFSet.{u}} (e : extension R G = N)
    (x : Next N omega a) (y : Next N a b) (z : Next N b c) :
    ThreePreserved R G a b c :=
  ⟨no_collapse_on_same_model e x,no_collapse_on_same_model e y,no_collapse_on_same_model e z⟩

variable (W : TransitiveZFC M) {a b c t : ZFSet.{u}} (v : Levels M l a b c t)
    (D : FirstStages M a c t) {G : Set D.full.Conditions}

structure NamedFirst (B : Ground M l) (D : FirstStages M a c t) (b : ZFSet.{u})
    (G : Set D.full.Conditions) : Prop extends FirstModels B D b G where
  fusion : ∀ Z ∈ M, ∀ s : Descent D.prep Z, ∃ p : D.prep.Conditions,
    p.val = Fusion M t Z ∧ ∀ n : ℕ, D.prep.le p (s.term n)
  prepNames : ThreePreserved D.prep (D.m3.left G) a b c
  productNames : ThreePreserved D.full G a b c
  realsIndex : RealIndex D.full G c
  delta : AddDelta (extension D.prep (D.m3.left G)) (prod c omega) D.reals
  projected :
    let Q := secondOrder B inputs.1 D.reals
    IsCohenEnding (K := c) (extension D.prep (D.m3.left G)) Q (D.m3.right G)
      (extension D.full G) ∧ ThreePreserved Q (D.m3.right G) a b c
  transfer : FourTransfer (extension D.prep (D.m3.left G)) (extension D.full G) c
  namedHost : ∃ σ, GroundName D.full σ ∧
    FourLabelsIn (extension D.prep (D.m3.left G)) (extension D.full G) c (val D.full G σ)

include B W v in
theorem named_first (g : Generic D.full G) : NamedFirst B D b G := by
  have f := first_models B W v D g
  have h := f.m2
  have x := add_delta B h.toTransitiveZFC h.includeGround D.add (B.space.prod v.third.1 B.nat)
  have d := D.m3.cohen_ending B W g (v.steps B).2.2 D.add
  obtain ⟨y,z,t,_⟩ := f.finalSize
  obtain ⟨p,q,r,_⟩ := f.arithmetic
  obtain ⟨σ,m,n,k⟩ := m3_named_labels B W v D g
  obtain ⟨j,l⟩ := first_higher B v D g
  exact ⟨f,fun _ m => prep_fusion B v D.m2 m,three_preserved rfl p q r,
    ⟨first_no_collapse B v D g,j,l⟩,first_real_index B v D g,x,
    ⟨⟨d.actual,x.ccc B h.toSpace h.includeGround,d.filter,d.same⟩,three_preserved d.same y z t⟩,
    m3_transfer B W v D g,σ,⟨m,n⟩,k⟩

end IU1634.Internal
