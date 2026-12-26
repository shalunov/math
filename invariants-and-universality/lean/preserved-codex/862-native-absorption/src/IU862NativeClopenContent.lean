import IU862NativeClopenMass

/-! Exact finite additivity and normalization of the physical clopen law. -/
open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4200000
set_option maxRecDepth 5600

theorem add_interchange {T zero add a b c d : M.obj} (op : AdditiveMass M T zero add)
    (pa : M.mem a T) (pb : M.mem b T) (pc : M.mem c T) (pd : M.mem d T) :
    Apply2 M add (Apply2 M add a b) (Apply2 M add c d) =
      Apply2 M add (Apply2 M add a c) (Apply2 M add b d) := by
  rw [op.assoc pa pb (additive_mem op pc pd),← op.assoc pb pc pd,op.comm pb pc,
    op.assoc pc pb pd,← op.assoc pa pc (additive_mem op pb pd)]

def PointAdd (M : Model.{u}) (add f g : M.obj) :=
  InternalGraph M (C M) (fun x => Apply2 M add (read M f x) (read M g x))

variable {Γ : Type u} {A : Ctx M Γ}

theorem pointAdd_graph (add f g : M.obj) :
    GraphOn M (C M) (PointAdd M add f g) (fun x => Apply2 M add (read M f x) (read M g x)) :=
  internal_graph_spec (vApply2 add ((V.const f).rd (V.root M)) ((V.const g).rd (V.root M)))

theorem pointAdd_read (add f g : M.obj) {x : M.obj} (hx : M.mem x (C M)) :
    read M (PointAdd M add f g) x = Apply2 M add (read M f x) (read M g x) :=
  at_read (pointAdd_graph add f g) hx

theorem vPointAdd (add : M.obj) {f g : Γ → M.obj} (df : V A f) (dg : V A g) :
    V A (fun t => PointAdd M add (f t) (g t)) := by
  apply V.spec (r:=fun t G => GraphOn M (C M) G (fun x =>
    Apply2 M add (read M (f t) x) (read M (g t) x)))
  · unfold GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    let x := V.last A.up.up
    exact (x.mem (V.const _)).and ((V.last A.up).up.eq
      (x.ord (vApply2 add (df.up.up.up.rd x) (dg.up.up.up.rd x))))
  · exact fun t G => ⟨fun h => M.ext _ _ fun z => (h z).trans (pointAdd_graph _ _ _ z).symm,
      by rintro rfl; exact pointAdd_graph _ _ _⟩

theorem pointAdd_maps {T zero add f g : M.obj} (op : AdditiveMass M T zero add)
    (df : Maps M (C M) T f) (dg : Maps M (C M) T g) :
    Maps M (C M) T (PointAdd M add f g) :=
  maps_of_graph (pointAdd_graph _ _ _) (fun _ h => additive_mem op (df.2 _ h) (dg.2 _ h))

theorem merge_pointAdd {T zero add f g : M.obj} (op : AdditiveMass M T zero add)
    (df : Maps M (C M) T f) (dg : Maps M (C M) T g) (n : N M) :
    MergeAt M add (PointAdd M add f g) n =
      PointAdd M add (MergeAt M add f n) (MergeAt M add g n) := by
  apply maps_eq_at (merge_maps op (pointAdd_maps op df dg) n)
    (pointAdd_maps op (merge_maps op df n) (merge_maps op dg n))
  intro x dx
  obtain ⟨r,rfl⟩ := (C_spec _).mp dx
  have h0 : M.mem (ChildTape M r n 0).v (C M) := (C_spec _).mpr ⟨_,rfl⟩
  have h1 : M.mem (ChildTape M r n 1).v (C M) := (C_spec _).mpr ⟨_,rfl⟩
  rw [merge_read,pointAdd_read _ _ _ h0,pointAdd_read _ _ _ h1,pointAdd_read _ _ _ dx,
    merge_read,merge_read]
  exact add_interchange op (df.2 _ h0) (dg.2 _ h0) (df.2 _ h1) (dg.2 _ h1)

theorem reduce_pointAdd {T zero add : M.obj} (op : AdditiveMass M T zero add) (n : N M) :
    ∀ f g, M.mem f (MapSpace M (C M) T) → M.mem g (MapSpace M (C M) T) →
      Reduce M T add (PointAdd M add f g) n =
        PointAdd M add (Reduce M T add f n) (Reduce M T add g n) := by
  apply D.ind (r:=fun n => ∀ f g, M.mem f (MapSpace M (C M) T) → M.mem g (MapSpace M (C M) T) →
    Reduce M T add (PointAdd M add f g) n =
      PointAdd M add (Reduce M T add f n) (Reduce M T add g n)) _ _ _ n
  · apply D.all
    apply D.all
    let f := (V.last (base M)).up
    let g := V.last (base M).up
    let k := (Num.norm (V.root M)).up.up
    exact (f.mem (V.const _)).imp ((g.mem (V.const _)).imp
      ((vReduce T add (vPointAdd add f g) k).eq
        (vPointAdd add (vReduce T add f k) (vReduce T add g k))))
  · intro f g df dg
    have fg := (mapSpace_spec _ _ _).mpr (pointAdd_maps op ((mapSpace_spec _ _ _).mp df)
      ((mapSpace_spec _ _ _).mp dg))
    rw [reduce_zero op fg,reduce_zero op df,reduce_zero op dg]
  · intro k ih f g df dg
    have mf := (mapSpace_spec _ _ _).mp df
    have mg := (mapSpace_spec _ _ _).mp dg
    rw [reduce_succ op ((mapSpace_spec _ _ _).mpr (pointAdd_maps op mf mg)),
      reduce_succ op df,reduce_succ op dg,merge_pointAdd op mf mg]
    exact ih _ _ ((mapSpace_spec _ _ _).mpr (merge_maps op mf k))
      ((mapSpace_spec _ _ _).mpr (merge_maps op mg k))

def Partition2 (M : Model.{u}) (E F G : M.obj) :=
  (∀ x, M.mem x E ↔ M.mem x F ∨ M.mem x G) ∧ (∀ x, ¬ (M.mem x F ∧ M.mem x G))

theorem marked_disjoint_union {T zero one add g E F G : M.obj} (op : AdditiveMass M T zero add)
    (p : ProjectiveCylinders M T one add g) (parts : Partition2 M E F G) (n : N M) :
    MarkedWeights M zero g E n =
      PointAdd M add (MarkedWeights M zero g F n) (MarkedWeights M zero g G n) := by
  apply maps_eq_at (marked_maps op p n) (pointAdd_maps op (marked_maps op p n) (marked_maps op p n))
  intro x cx
  obtain ⟨r,rfl⟩ := (C_spec _).mp cx
  rw [pointAdd_read _ _ _ cx,marked_read,marked_read,marked_read]
  unfold MarkValue
  have mem := p.1.2 _ (pair_mem n.ok cx)
  by_cases a : M.mem r.v F
  · have b : ¬ M.mem r.v G := fun x => parts.2 _ ⟨a,x⟩
    rw [ite_eq_left ((parts.1 _).mpr (.inl a)),ite_eq_left a,ite_eq_right b,op.add_zero mem]
  · by_cases b : M.mem r.v G
    · rw [ite_eq_left ((parts.1 _).mpr (.inr b)),ite_eq_right a,ite_eq_left b,op.zero_add mem]
    · rw [ite_eq_right (fun e => ((parts.1 _).mp e).elim a b),
        ite_eq_right a,ite_eq_right b,op.zero_add op.zero_mem]

theorem clopen_value_disjoint_union {T zero one add g E F G : M.obj}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g)
    (parts : Partition2 M E F G) (n : N M) :
    ClopenValueAt M T zero add g E n =
      Apply2 M add (ClopenValueAt M T zero add g F n) (ClopenValueAt M T zero add g G n) := by
  unfold ClopenValueAt
  rw [marked_disjoint_union op p parts,
    reduce_pointAdd op n _ _ ((mapSpace_spec _ _ _).mpr (marked_maps op p n))
      ((mapSpace_spec _ _ _).mpr (marked_maps op p n)),
    pointAdd_read _ _ _ ((C_spec _).mpr ⟨_,rfl⟩)]

theorem clopen_disjoint_union {T zero one add g E F G : M.obj}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g)
    (parts : Partition2 M E F G) (hF : InternallyClopen M F) (hG : InternallyClopen M G) :
    InternallyClopen M E ∧ ClopenMass M T zero add g E =
      Apply2 M add (ClopenMass M T zero add g F) (ClopenMass M T zero add g G) := by
  obtain ⟨f,m,fm⟩ := hF
  obtain ⟨g',n,gn⟩ := hG
  let k := plus m n
  have a := tapeLocal_mono fm (leP m n)
  have b := tapeLocal_mono gn (leQ m n)
  have e : TapeLocal M E k := by
    intro x y r
    rw [parts.1,parts.1,a x y r,b x y r]
  refine ⟨⟨fun x h => ((parts.1 _).mp h).elim (f _) (g' _),k,e⟩,?_⟩
  rw [mass_of_depth op p e,mass_of_depth op p a,mass_of_depth op p b,clopen_value_disjoint_union op p parts]

theorem clopen_empty (M : Model.{u}) : InternallyClopen M M.empty :=
  ⟨fun x h => (M.empty_spec x h).elim,0,fun x y _ =>
    ⟨fun h => (M.empty_spec x.v h).elim,fun h => (M.empty_spec y.v h).elim⟩⟩

theorem clopen_full (M : Model.{u}) : InternallyClopen M (C M) :=
  ⟨fun _ h => h,0,fun x y _ => ⟨fun _ => (C_spec _).mpr ⟨y,rfl⟩,fun _ => (C_spec _).mpr ⟨x,rfl⟩⟩⟩

theorem clopen_mass_empty {T zero one add g : M.obj}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g) :
    ClopenMass M T zero add g M.empty = zero := by
  have d : TapeLocal M M.empty 0 := fun x y _ =>
    ⟨fun h => (M.empty_spec x.v h).elim,fun h => (M.empty_spec y.v h).elim⟩
  rw [mass_of_depth op p d,ClopenValueAt,reduce_zero op
    ((mapSpace_spec _ _ _).mpr (marked_maps op p 0)),marked_read,MarkValue,ite_eq_right (M.empty_spec _)]

theorem clopen_mass_full {T zero one add g : M.obj}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g) :
    ClopenMass M T zero add g (C M) = one := by
  have d : TapeLocal M (C M) 0 := fun x y _ =>
    ⟨fun _ => (C_spec _).mpr ⟨y,rfl⟩,fun _ => (C_spec _).mpr ⟨x,rfl⟩⟩
  rw [mass_of_depth op p d,ClopenValueAt,reduce_zero op
    ((mapSpace_spec _ _ _).mpr (marked_maps op p 0)),marked_read,MarkValue,
    ite_eq_left ((C_spec _).mpr ⟨_,rfl⟩),p.2.1]

def ClopenContent (M : Model.{u}) (T zero one add v : M.obj) :=
  Maps M (ClopenSpace M) T v ∧ read M v M.empty = zero ∧ read M v (C M) = one ∧
    ∀ E F G, Partition2 M E F G → InternallyClopen M F → InternallyClopen M G →
      read M v E = Apply2 M add (read M v F) (read M v G)

theorem projective_clopen_content {T zero one add g : M.obj}
    (op : AdditiveMass M T zero add) (p : ProjectiveCylinders M T one add g) :
    ClopenContent M T zero one add (ClopenLaw M T zero add g) := by
  have h := clopenLaw_graph (M:=M) T zero add g
  refine ⟨clopenLaw_maps op p,?_,?_,?_⟩
  · rw [at_read h ((clopenSpace_spec _).mpr (clopen_empty M)),clopen_mass_empty op p]
  · rw [at_read h ((clopenSpace_spec _).mpr (clopen_full M)),clopen_mass_full op p]
  · intro E F G eq f g'
    obtain ⟨e,a⟩ := clopen_disjoint_union op p eq f g'
    rwa [at_read h ((clopenSpace_spec _).mpr e),at_read h ((clopenSpace_spec _).mpr f),
      at_read h ((clopenSpace_spec _).mpr g')]

end IU862.Native.Iteration.Raw
end
