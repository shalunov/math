import TopExtension1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t Y : ZFSet.{u}} {P : Plain M a b c}

include B in
theorem top_union (v : Levels M l a b c t) (m : AtMost M a Y) (sub : Y ⊆ P.full.carrier)
    (d : ComparableTops M b Y) :
    ∃ A ∈ M, ∃ R ∈ M, Tier M c b b A R ∧
      ∀ x ∈ Y, ∀ C U, TopRow M x (pair C U) → Locks b A R C U := by
  obtain ⟨V,vm,w⟩ := rows B.space v.third.1 v.second.1 v.second.1
  let F := relation Y V (TopRow M)
  have fm : F ∈ M := B.rel m.1 vm (by unfold TopRow; internal_def)
  have total (x) (u : x ∈ Y) :
      ∃ A ∈ M, ∃ R ∈ M, AtTier M F x A R ∧ Tier M c b b A R := by
    obtain ⟨_,_,_,_,_,rfl,h⟩ := to_form P (sub u)
    exact ⟨_,h.outer,_,h.top,⟨_,B.space.pairing h.outer h.top,rel_mem.mpr
      ⟨u,(w _).mpr ⟨_,h.outer,_,h.top,rfl,h.first⟩,h.topRow B⟩,rfl⟩,h.first⟩
  have spec {x A R} (e : AtTier M F x A R) : TopRow M x (pair A R) := by
    obtain ⟨_,_,i,rfl⟩ := e
    exact (rel_mem.mp i).2.2
  have same {x A R C U} (i : AtTier M F x A R) (j : AtTier M F x C U) :=
    pair_inj.mp (top_unique (spec i) (spec j))
  have le {x y A R C U} (l : TopBelow M b x y) (i : AtTier M F x A R)
      (j : AtTier M F y C U) : Locks b A R C U := by
    obtain ⟨_,_,_,_,a,q,t⟩ := l
    rw [top_unique a (spec i),top_unique q (spec j)] at t
    exact row_pair t
  have f : RowFamily M c b b Y F := by
    refine ⟨m.1,fm,total,fun i j => same i j,?_⟩
    intro p i q j _ _ _ _ e l
    rcases d _ i _ j with z|z
    · obtain ⟨_,am,_,rm,k,_⟩ := total _ i
      obtain ⟨rfl,rfl⟩ := same e k
      exact ⟨_,i,_,am,_,rm,k,locks_id _ _ _,le z k l⟩
    obtain ⟨_,am,_,rm,k,_⟩ := total _ j
    obtain ⟨rfl,rfl⟩ := same l k
    exact ⟨_,j,_,am,_,rm,k,le z k e,locks_id _ _ _⟩
  have r := v.bc B
  refine ⟨_,f.rows_in B v.third.1,_,f.points_in B v.third.1 v.second.1,
    f.tier B (v.steps B).2.1 r.2 r.1 m.2,?_⟩
  intro x i C U t
  obtain ⟨_,am,_,rm,k,_⟩ := total _ i
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (top_unique t (spec k))
  exact f.locks B i am rm k

include B in
theorem top_fusion (v : Levels M l a b c t) (x : P.full.Conditions)
    (m : AtMost M a Y) (sub : Y ⊆ P.full.carrier) (d : ComparableTops M b Y)
    (base : ∀ y ∈ Y, TopBelow M b y x.val) :
    ∃ z : P.full.Conditions, P.full.le z x ∧ ∀ y ∈ Y, TopBelow M b z.val y := by
  obtain ⟨p,A,R,D,S,e,h⟩ := to_form P x.property
  obtain rfl : x = ⟨_,h.mem⟩ := Subtype.ext e
  let r := Raw p A R D S
  have xm := B.transitive P.full.carrier_mem h.mem
  have k := (v.steps B).2.1.base
  have u : AtMost M a {r} := ⟨singleton_in B.space xm,B.singleton_bound k xm⟩
  let Z := {r} ∪ Y
  have s : Z ⊆ P.full.carrier := fun _ t => (mem_union.mp t).elim
    (fun z => (mem_singleton.mp z).symm ▸ h.mem) (fun z => sub z)
  have t : ComparableTops M b Z := by
    intro i j x l
    rcases mem_union.mp j with j|j <;> rcases mem_union.mp l with l|l
    · rw [mem_singleton.mp j,mem_singleton.mp l]
      exact .inl (h.below B h (locks_id _ _ _))
    · rw [mem_singleton.mp j]
      exact .inr (base _ l)
    · rw [mem_singleton.mp l]
      exact .inl (base _ j)
    exact d _ j _ l
  obtain ⟨C,cm,U,um,a,g⟩ := top_union B v (u.sum B m k) s t
  have l := g _ (mem_union.mpr (.inl (mem_singleton.mpr rfl))) _ _ (h.topRow B)
  have w : Form P p C U D S := ⟨h.add,cm,um,h.inner,h.thin,a,h.second,fun _ t => l.2.1 (h.agrees t)⟩
  refine ⟨⟨_,w.mem⟩,w.le B h (P.add.refl _) l (locks_id _ _ _),?_⟩
  intro y j
  obtain ⟨_,_,_,_,_,rfl,h'⟩ := to_form P (sub j)
  exact w.below B h' (g _ (mem_union.mpr (.inr j)) _ _ (h'.topRow B))

end IU1634.Internal
