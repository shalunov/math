import IU862NativeClopenCompact

/-! On a genuinely model-coded disjoint clopen cover of a clopen set,
the finite partial sums are a model graph and stabilize at the union
mass. This is premeasure additivity wherever the union is clopen. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 5600

def PrefixUnion (M : Model.{u}) (G : M.obj) (n : N M) :=
  collect M fun x => M.mem x (C M) ∧ ∃ i : N M, i < n ∧ M.mem x (read M G i.v)

variable {Γ : Type u} {A : Ctx M Γ}

theorem dPrefixHit {G x : Γ → M.obj} {n : Γ → N M} (dG : V A G) (dx : V A x) (dn : Num A n) :
    D A (fun t => ∃ i : N M, i < n t ∧ M.mem (x t) (read M (G t) i.v)) := by
  apply D.exN
  let i := Num.norm (V.last A)
  exact (i.lt dn.up).and (dx.up.mem (dG.up.rd i.v))

theorem prefixUnion_spec (G : M.obj) (n : N M) (x : M.obj) :
    M.mem x (PrefixUnion M G n) ↔ M.mem x (C M) ∧
      ∃ i : N M, i < n ∧ M.mem x (read M G i.v) :=
  collect_spec _ (sep _ (dPrefixHit (V.const G) (V.root M) (Num.const n))) _

theorem vPrefixUnion {G : Γ → M.obj} {n : Γ → N M} (dG : V A G) (dn : Num A n) :
    V A (fun t => PrefixUnion M (G t) (n t)) := by
  apply V.spec (r:=fun t B => ∀ x, M.mem x B ↔ M.mem x (C M) ∧
    ∃ i : N M, i < n t ∧ M.mem x (read M (G t) i.v))
  · apply D.all
    let x := V.last A.up
    exact (x.mem (V.last A).up).iff ((x.mem (V.const _)).and (dPrefixHit dG.up.up x dn.up.up))
  · exact fun t B => ⟨fun h => M.ext _ _ fun z => (h z).trans (prefixUnion_spec _ _ z).symm,
      by rintro rfl; exact prefixUnion_spec _ _⟩

theorem prefixUnion_zero (G : M.obj) : PrefixUnion M G 0 = M.empty := by
  apply M.ext
  intro x
  rw [prefixUnion_spec]
  exact ⟨fun ⟨_,i,h,_⟩ => (lt0 i h).elim,fun h => (M.empty_spec _ h).elim⟩

theorem prefixUnion_chain (G : M.obj) {m n : N M} (h : m ≤ n) :
    M.sub (PrefixUnion M G m) (PrefixUnion M G n) := by
  intro x p
  rw [prefixUnion_spec] at p ⊢
  exact ⟨p.1,let ⟨i,e,mem⟩ := p.2; ⟨i,tll e h,mem⟩⟩

theorem prefixUnion_succ (G : M.obj) (n : N M)
    (sub : M.sub (read M G n.v) (C M)) (x : M.obj) :
    M.mem x (PrefixUnion M G (S n)) ↔
      M.mem x (PrefixUnion M G n) ∨ M.mem x (read M G n.v) := by
  simp only [prefixUnion_spec]
  constructor
  · rintro ⟨c,i,u,e⟩
    rcases ltS.mp u with rfl|l
    · exact .inr e
    · exact .inl ⟨c,i,l,e⟩
  · rintro (⟨c,i,h,e⟩|e)
    · exact ⟨c,i,ltS.mpr (.inr h),e⟩
    · exact ⟨sub _ e,n,next n,e⟩

def ClopenRoster (M : Model.{u}) (G : M.obj) :=
  Maps M M.omega (ClopenSpace M) G

theorem prefixUnion_clopen {G : M.obj} (h : ClopenRoster M G) (n : N M) :
    InternallyClopen M (PrefixUnion M G n) := by
  apply D.ind (r:=fun n => InternallyClopen M (PrefixUnion M G n)) _ _ _ n
  · exact dClopen (vPrefixUnion (V.const G) (Num.norm (V.root M)))
  · rw [prefixUnion_zero]
    exact clopen_empty M
  · rintro j ⟨s,m,a⟩
    obtain ⟨sub,n,b⟩ := (clopenSpace_spec _).mp (h.2 _ j.ok)
    have me := tapeLocal_mono a (leP m n)
    have ne := tapeLocal_mono b (leQ m n)
    refine ⟨fun x h => ((prefixUnion_succ G j sub x).mp h).elim (s x) (sub x),plus m n,?_⟩
    intro x y ac
    rw [prefixUnion_succ G j sub,prefixUnion_succ G j sub,me x y ac,ne x y ac]

def DisjointRoster (M : Model.{u}) (G : M.obj) :=
  ∀ i j : N M, i < j → ∀ x, ¬ (M.mem x (read M G i.v) ∧ M.mem x (read M G j.v))

theorem prefixUnion_partition {G : M.obj} (h : ClopenRoster M G) (d : DisjointRoster M G)
    (n : N M) : Partition2 M (PrefixUnion M G (S n)) (PrefixUnion M G n) (read M G n.v) := by
  refine ⟨prefixUnion_succ G n ((clopenSpace_spec _).mp (h.2 _ n.ok)).1,?_⟩
  rintro x ⟨a,b⟩
  obtain ⟨_,i,e,f⟩ := (prefixUnion_spec _ _ _).mp a
  exact d i n e x ⟨f,b⟩

def PrefixSums (M : Model.{u}) (T zero add g G : M.obj) :=
  InternalGraph M M.omega (fun k => ClopenMass M T zero add g (PrefixUnion M G (asN M k)))

theorem prefixSums_graph (T zero add g G : M.obj) :
    GraphOn M M.omega (PrefixSums M T zero add g G)
      (fun k => ClopenMass M T zero add g (PrefixUnion M G (asN M k))) :=
  internal_graph_spec (vClopenMass T zero add g (vPrefixUnion (V.const G) (Num.norm (V.root M))))

theorem prefixSums_read (T zero add g G : M.obj) (k : N M) :
    read M (PrefixSums M T zero add g G) k.v = ClopenMass M T zero add g (PrefixUnion M G k) := by
  rw [at_read (prefixSums_graph _ _ _ _ _) k.ok,asN_v]

theorem prefixSums_maps {T zero one add g G : M.obj} (op : AdditiveMass M T zero add)
    (p : ProjectiveCylinders M T one add g) (h : ClopenRoster M G) :
    Maps M M.omega T (PrefixSums M T zero add g G) := by
  apply maps_of_graph (prefixSums_graph _ _ _ _ _)
  intro k _
  obtain ⟨_,n,d⟩ := prefixUnion_clopen h (asN M k)
  rw [mass_of_depth op p d]
  exact clopen_value_mem op p n

theorem prefixSums_zero {T zero one add g G : M.obj} (op : AdditiveMass M T zero add)
    (p : ProjectiveCylinders M T one add g) :
    read M (PrefixSums M T zero add g G) (0 : N M).v = zero := by
  rw [prefixSums_read,prefixUnion_zero,clopen_mass_empty op p]

theorem prefixSums_succ {T zero one add g G : M.obj} (op : AdditiveMass M T zero add)
    (p : ProjectiveCylinders M T one add g) (h : ClopenRoster M G) (d : DisjointRoster M G) (k : N M) :
    read M (PrefixSums M T zero add g G) (S k).v =
      Apply2 M add (read M (PrefixSums M T zero add g G) k.v)
        (ClopenMass M T zero add g (read M G k.v)) := by
  rw [prefixSums_read,prefixSums_read]
  exact (clopen_disjoint_union op p (prefixUnion_partition h d k) (prefixUnion_clopen h k)
    ((clopenSpace_spec _).mp (h.2 _ k.ok))).2

def CoversByRoster (M : Model.{u}) (G E : M.obj) :=
  ∀ x, M.mem x E ↔ ∃ i : N M, M.mem x (read M G i.v)

theorem clopen_finite_subcover {G E : M.obj} (h : ClopenRoster M G) (c : InternallyClopen M E)
    (covers : CoversByRoster M G E) : ∃ n : N M, PrefixUnion M G n = E := by
  obtain ⟨n,q⟩ := compact_countable_open_cover (tapeLocal_closed c.2.choose_spec)
    (fun i => tapeLocal_open (((clopenSpace_spec _).mp (h.2 _ i.ok)).2.choose_spec))
    (fun x hx => (covers x.v).mp hx)
  refine ⟨n,M.ext _ _ ?_⟩
  intro x
  rw [prefixUnion_spec]
  constructor
  · rintro ⟨_,i,_,a⟩
    exact (covers _).mpr ⟨i,a⟩
  · intro e
    have cx := c.1 x e
    obtain ⟨r,rfl⟩ := (C_spec _).mp cx
    exact ⟨cx,q r e⟩

theorem premeasure_stabilizes {T zero one add g G E : M.obj} (op : AdditiveMass M T zero add)
    (p : ProjectiveCylinders M T one add g) (h : ClopenRoster M G) (d : DisjointRoster M G)
    (c : InternallyClopen M E) (cover : CoversByRoster M G E) :
    Maps M M.omega T (PrefixSums M T zero add g G) ∧
    read M (PrefixSums M T zero add g G) (0 : N M).v = zero ∧
    (∀ k : N M, read M (PrefixSums M T zero add g G) (S k).v =
       Apply2 M add (read M (PrefixSums M T zero add g G) k.v)
         (ClopenMass M T zero add g (read M G k.v))) ∧
    ∃ n : N M, ∀ k : N M, n ≤ k → read M (PrefixSums M T zero add g G) k.v =
      ClopenMass M T zero add g E := by
  refine ⟨prefixSums_maps op p h,prefixSums_zero op p,prefixSums_succ op p h d,?_⟩
  obtain ⟨n,en⟩ := clopen_finite_subcover h c cover
  refine ⟨n,fun k nk => ?_⟩
  rw [prefixSums_read]
  have e : PrefixUnion M G k = E := by
    apply M.ext
    intro x
    exact ⟨fun a => let ⟨_,i,_,z⟩ := (prefixUnion_spec _ _ _).mp a; (cover x).mpr ⟨i,z⟩,
       fun a => prefixUnion_chain G nk x (en.symm ▸ a)⟩
  rw [e]

end IU862.Native.Iteration.Raw
end
