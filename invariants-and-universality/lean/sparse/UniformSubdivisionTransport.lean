module
public import GraphHostPooling

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.UniformSubdivision.Weak
open EdgeOrientation
variable {V W : Type u} {G : SimpleGraph V} {H : SimpleGraph W}

/- The orientation adjustment from UniformMap requires only an injective
edge homomorphism, since every edge's interior is private. -/
/-- The actual edge image may use either order of the chosen endpoint pair. -/
theorem edge_order (f : G →g H) (e : G.edgeSet) :
    (f (left e) = left (f.mapEdgeSet e) ∧ f (right e) = right (f.mapEdgeSet e)) ∨
    (f (left e) = right (f.mapEdgeSet e) ∧ f (right e) = left (f.mapEdgeSet e)) := by
  apply Sym2.eq_iff.mp
  calc
    s(f (left e),f (right e)) = Sym2.map f e.val := by rw [represent e, Sym2.map_mk]
    _ = _ := represent (f.mapEdgeSet e)

noncomputable def imageIndex (f : G →g H) (e : G.edgeSet) {n : ℕ} (i : Fin (n+1)) :
    Fin (n+1) := by
  classical
  exact if f (left e) = left (f.mapEdgeSet e) then i else i.rev

theorem index_same (f : G →g H) {e : G.edgeSet} {n : ℕ} (i : Fin (n+1))
    (h : f (left e) = left (f.mapEdgeSet e)) : imageIndex f e i = i := by
  unfold imageIndex
  exact ite_eq_left h

theorem index_flip (f : G →g H) {e : G.edgeSet} {n : ℕ} (i : Fin (n+1))
    (h : f (left e) = right (f.mapEdgeSet e)) : imageIndex f e i = i.rev := by
  unfold imageIndex
  exact ite_eq_right (fun h' => EdgeOrientation.ne (f.mapEdgeSet e) (h'.symm.trans h))

theorem index_injective (f : G →g H) (e : G.edgeSet) (n : ℕ) :
    Function.Injective (fun i : Fin (n+1) => imageIndex f e i) := by
  intro i j h
  change imageIndex f e i = imageIndex f e j at h
  rcases edge_order f e with ⟨h',_⟩ | ⟨h',_⟩
  · rwa [index_same f i h',index_same f j h'] at h
  · rw [index_flip f i h',index_flip f j h',Fin.rev_inj] at h
    exact h

noncomputable def vertexMap (f : G →g H) (n : ℕ) :
    UniformVertex G n → UniformVertex H n
  | .inl x => .inl (f x)
  | .inr (e,i) => .inr (f.mapEdgeSet e,imageIndex f e i)

theorem vertexMap_injective (f : G →g H) (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (vertexMap f n) := by
  rintro (x|⟨e,i⟩) (y|⟨d,j⟩) h
  · exact congrArg Sum.inl (hf (Sum.inl.inj h))
  · cases h
  · cases h
  · have he : f.mapEdgeSet e = f.mapEdgeSet d := congrArg Prod.fst (Sum.inr.inj h)
    have ee : e = d := SimpleGraph.Hom.mapEdgeSet.injective f hf he
    subst d
    have hi : imageIndex f e i = imageIndex f e j := congrArg Prod.snd (Sum.inr.inj h)
    have ei : i = j := index_injective f e n hi
    rw [ei]

theorem vertexMap_preserves_old_mid (f : G →g H) (hf : Function.Injective f) (n : ℕ)
    (x : V) (e : G.edgeSet) (i : Fin (n+1)) :
    (graph H n).Adj (vertexMap f n (.inl x)) (vertexMap f n (.inr (e,i))) ↔
    (graph G n).Adj (.inl x) (.inr (e,i)) := by
  change (f x = left (f.mapEdgeSet e) ∧ (imageIndex f e i).val = 0) ∨
      (f x = right (f.mapEdgeSet e) ∧ (imageIndex f e i).val = n) ↔
    (x = left e ∧ i.val = 0) ∨ (x = right e ∧ i.val = n)
  rcases edge_order f e with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [index_same f i hl,← hl,← hr, hf.eq_iff, hf.eq_iff]
  · rw [index_flip f i hl,← hl,← hr, hf.eq_iff, hf.eq_iff]
    have h₀ : i.rev.val = 0 ↔ i.val = n := by simp only [Fin.val_rev]; omega
    have hn : i.rev.val = n ↔ i.val = 0 := by simp only [Fin.val_rev]; omega
    rw [h₀,hn,or_comm]

noncomputable def embedding (f : G →g H) (hf : Function.Injective f) (n : ℕ) : graph G n ↪g graph H n where
  toFun := vertexMap f n
  inj' := vertexMap_injective f hf n
  map_rel_iff' := by
    rintro (x|⟨e,i⟩) (y|⟨d,j⟩)
    · rfl
    · exact vertexMap_preserves_old_mid f hf n x d j
    · exact ⟨fun h => ((vertexMap_preserves_old_mid f hf n y e i).mp h.symm).symm,
        fun h => ((vertexMap_preserves_old_mid f hf n y e i).mpr h.symm).symm⟩
    · change (f.mapEdgeSet e = f.mapEdgeSet d ∧
          ((imageIndex f e i).val+1 = (imageIndex f d j).val ∨
            (imageIndex f d j).val+1 = (imageIndex f e i).val)) ↔
        (e = d ∧ (i.val+1 = j.val ∨ j.val+1 = i.val))
      rw [(SimpleGraph.Hom.mapEdgeSet.injective f hf).eq_iff]
      by_cases h : e = d
      · subst d
        simp only [true_and,eq_self]
        rcases edge_order f e with ⟨h',_⟩ | ⟨h',_⟩
        · rw [index_same f i h',index_same f j h']
        · rw [index_flip f i h',index_flip f j h']
          simp only [Fin.val_rev]
          omega
      · simp [h]

@[simp] theorem embedding_old (f : G →g H) (hf : Function.Injective f) (n : ℕ) (x : V) :
    embedding f hf n (.inl x) = .inl (f x) := rfl

theorem embedding_valency (f : G →g H) (hi : Function.Injective f) (hf : PreservesValency G H f) (n : ℕ) :
    PreservesValency (graph G n) (graph H n) (embedding f hi n) := by
  rintro (x|⟨e,i⟩)
  · change valency (graph G n) (.inl x) = valency (graph H n) (.inl (f x))
    simpa [old_valency] using hf x
  · change valency (graph G n) (.inr (e,i)) =
      valency (graph H n) (.inr (f.mapEdgeSet e,imageIndex f e i))
    rw [mid_valency,mid_valency]

#print axioms embedding_valency
end IU.Root.UniformSubdivision.Weak
@[expose] public section
open scoped Cardinal
namespace IU.Root
variable {V W : Type u}

/-- Extract every indexed step from the already verified degree-two trace. -/
theorem Through.indexed {H : SimpleGraph W} {n : ℕ} {p v y : W}
    (h : Through H n p v y) (hp : H.Adj p v) :
    ∃ a : ℕ → W, a 0 = p ∧ a 1 = v ∧ a (n+1) = y ∧
      (∀ k < n+1, H.Adj (a k) (a (k+1))) ∧
      (∀ k, 0 < k → k < n+1 → valency H (a k) = 2) ∧
      (∀ k, k+2 ≤ n+1 → a (k+2) ≠ a k) := by
  induction h with
  | stop p v =>
    let a : ℕ → W | 0 => p | _+1 => v
    refine ⟨a,rfl,rfl,rfl,?_,?_,?_⟩
    · intro k hk
      have h : k = 0 := by omega
      subst k
      exact hp
    · intro k h0 h1
      omega
    · intro k h
      omega
  | @step n p v w y hdeg hp' hv hne rest ih =>
    obtain ⟨b,hb0,hb1,hby,hbs,hbd,hbn⟩ := ih hv
    let a : ℕ → W | 0 => p | k+1 => b k
    refine ⟨a,rfl,hb0,hby,?_,?_,?_⟩
    · intro k hk
      cases k with
      | zero =>
        change H.Adj p (b 0)
        rw [hb0]
        exact hp'
      | succ k => exact hbs k (by omega)
    · intro k h0 hk
      cases k with
      | zero => omega
      | succ k =>
        change valency H (b k) = 2
        by_cases h : k = 0
        · subst k
          rwa [hb0]
        · exact hbd k (by omega) (by omega)
    · intro k hk
      cases k with
      | zero =>
        change b 1 ≠ p
        rwa [hb1]
      | succ k => exact hbn k (by omega)

/-- The printed nonbacktracking corridor test is exactly symmetric, even
if the ambient host is not a subdivision and contains arbitrary cycles. -/
theorem through_corridor_reverse {H : SimpleGraph W} {n : ℕ} {x y : W}
    (h : Nonempty {z : CorridorEnds H n x // z.val = y}) :
    Nonempty {z : CorridorEnds H n y // z.val = x} := by
  obtain ⟨⟨⟨t,a,ha⟩,ht⟩⟩ := h
  change t = y at ht
  subst t
  obtain ⟨f,hf0,hf1,hfL,hfs,hfd,hfn⟩ := ha.indexed a.property
  let r (k : ℕ) := f (n+1-k)
  have hr0 : r 0 = y := by simpa [r]
  have hrL : r (n+1) = x := by simpa [r]
  have hrs (k : ℕ) (hk : k < n+1) : H.Adj (r k) (r (k+1)) := by
    have h1 : n+1-k = (n+1-(k+1))+1 := by omega
    change H.Adj (f (n+1-k)) (f (n+1-(k+1)))
    rw [h1]
    exact (hfs (n+1-(k+1)) (by omega)).symm
  have hrd (k : ℕ) (h0 : 0 < k) (hk : k < n+1) : valency H (r k) = 2 :=
    hfd (n+1-k) (by omega) (by omega)
  have hrn (k : ℕ) (hk : k+2 ≤ n+1) : r (k+2) ≠ r k := by
    have h1 : n+1-k = (n+1-(k+2))+2 := by omega
    change f (n+1-(k+2)) ≠ f (n+1-k)
    rw [h1]
    exact (hfn (n+1-(k+2)) (by omega)).symm
  have ht := through_of_corridor_sequence r (n+1) hrs hrd hrn n 0 (by omega)
  have ht' : Through H n y (r 1) x := by simpa only [Nat.zero_add,hr0,hrL] using ht
  exact ⟨⟨⟨x,⟨r 1,hr0 ▸ hrs 0 (by omega)⟩,ht'⟩,rfl⟩⟩

def corridorAdj (H : SimpleGraph W) (n : ℕ) (x y : W) : Prop :=
  x ≠ y ∧ Nonempty {z : CorridorEnds H n x // z.val = y}

def corridorGraph (H : SimpleGraph W) (n : ℕ) : SimpleGraph W where
  Adj := corridorAdj H n
  symm.symm := fun _ _ h => ⟨h.1.symm,through_corridor_reverse h.2⟩
  loopless.irrefl := fun _ h => h.1 rfl

theorem corridorGraph_valency_le (H : SimpleGraph W) (n : ℕ) (x : W) :
    valency (corridorGraph H n) x ≤ valency H x := by
  classical
  let e (y : (corridorGraph H n).neighborSet x) : CorridorEnds H n x :=
    (Classical.choice y.property.2).val
  have he (y : (corridorGraph H n).neighborSet x) : (e y).val = y.val :=
    (Classical.choice y.property.2).property
  have hI : Function.Injective e := by
    intro y z h
    exact Subtype.ext ((he y).symm.trans ((congrArg Subtype.val h).trans (he z)))
  exact (Cardinal.mk_le_of_injective hI).trans (mk_corridorEnds_le H n x)

section Decode
variable {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}

/-- Actual weak decoding of a uniformly subdivided guest in an arbitrary
host. In particular the decoded ambient degrees cannot be inflated by
false corridors, even at finite original valencies. -/
def corridorDecodedHom (f : UniformSubdivision.graph G n ↪g H)
    (hv : PreservesValency (UniformSubdivision.graph G n) H f) :
    G →g corridorGraph H (n+1) where
  toFun := fun x => f (UniformSubdivision.old G n x)
  map_rel' := by
    intro x y h
    let S := UniformSubdivision.realization G n
    exact ⟨(f.injective.comp S.old.injective).ne h.ne,
      ⟨⟨mappedCorridor f hv (S.edge_trace h),rfl⟩⟩⟩

theorem corridorDecodedHom_injective (f : UniformSubdivision.graph G n ↪g H)
    (hv : PreservesValency (UniformSubdivision.graph G n) H f) :
    Function.Injective (corridorDecodedHom f hv) :=
  f.injective.comp (UniformSubdivision.old G n).injective

theorem corridorDecodedHom_valency (f : UniformSubdivision.graph G n ↪g H)
    (hv : PreservesValency (UniformSubdivision.graph G n) H f) :
    PreservesValency G (corridorGraph H (n+1)) (corridorDecodedHom f hv) := by
  intro x
  apply le_antisymm
  · let q := corridorDecodedHom f hv
    let e (y : G.neighborSet x) : (corridorGraph H (n+1)).neighborSet (q x) :=
      ⟨q y.val,q.map_adj y.property⟩
    exact Cardinal.mk_le_of_injective (f := e) (fun y z h => Subtype.ext
      (corridorDecodedHom_injective f hv (congrArg Subtype.val h)))
  · have he := corridorGraph_valency_le H (n+1) (f (UniformSubdivision.old G n x))
    exact he.trans_eq ((hv _).symm.trans ((UniformSubdivision.realization G n).valency_old x))

end Decode

#print axioms through_corridor_reverse
#print axioms corridorGraph_valency_le
#print axioms corridorDecodedHom_valency
end IU.Root

@[expose] public section
open scoped Cardinal
universe z
namespace IU.Root
noncomputable section

/-- Weak means edge preserving and injective, with exact ambient valency. -/
def WeakValencyEmbedding {V W : Type z} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : G →g H, Function.Injective f ∧ PreservesValency G H f

def InducedValencyEmbedding {V W : Type z} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : G ↪g H, PreservesValency G H f

theorem mk_uniformVertex_le_of_card {V : Type z} (G : SimpleGraph V) (n : ℕ)
    {κ : Cardinal.{z}} (hω : ℵ₀ ≤ κ) (hV : Cardinal.mk V ≤ κ) :
    Cardinal.mk (UniformVertex G n) ≤ κ := by
  have hEdge : Cardinal.mk G.edgeSet ≤ κ := calc
      _ ≤ Cardinal.mk (Sym2 V) := Cardinal.mk_subtype_le _
      _ ≤ Cardinal.mk (V × V) := Cardinal.mk_le_of_surjective Sym2.mk_surjective
      _ = Cardinal.mk V * Cardinal.mk V := by rw [Cardinal.mk_prod,Cardinal.lift_id]
      _ ≤ κ*κ := mul_le_mul' hV hV
      _ = κ := Cardinal.mul_eq_self hω
  have hn : (↑(n+1) : Cardinal.{z}) ≤ κ := Cardinal.natCast_lt_aleph0.le.trans hω
  have hMid : Cardinal.mk (G.edgeSet × Fin (n+1)) ≤ κ := by
    rw [Cardinal.mk_prod,Cardinal.lift_uzero,Cardinal.lift_mk_fin]
    exact (mul_le_mul' hEdge hn).trans_eq (Cardinal.mul_eq_self hω)
  rw [Cardinal.mk_sum,Cardinal.lift_id,Cardinal.lift_id]
  exact (add_le_add hV hMid).trans_eq (Cardinal.add_eq_self hω)

def subdivideGraphCode {κ : Cardinal.{z}} (hκ : ℵ₀ ≤ κ) (n : ℕ) (G : GraphCode κ) : GraphCode κ :=
  GraphCode.ofGraph (UniformSubdivision.graph G.graph n)
    (mk_uniformVertex_le_of_card G.graph n hκ G.cardVertsLe)

def subdivideGraphCodeIso {κ : Cardinal.{z}} (hκ : ℵ₀ ≤ κ) (n : ℕ) (G : GraphCode κ) :
    UniformSubdivision.graph G.graph n ≃g (subdivideGraphCode hκ n G).graph :=
  GraphCode.normalIso _ (mk_uniformVertex_le_of_card G.graph n hκ G.cardVertsLe)

def corridorGraphCode {κ : Cardinal.{z}} (n : ℕ) (H : GraphCode κ) : GraphCode κ :=
  ⟨H.verts,corridorGraph H.graph n⟩

def subdivideCappedGraph {κ : Cardinal.{z}} (hκ : ℵ₀ ≤ κ) (n : ℕ) (G : CappedGraph κ) :
    CappedGraph κ := by
  refine ⟨subdivideGraphCode hκ n G.val,fun x => ?_⟩
  let e := subdivideGraphCodeIso hκ n G.val
  rw [valency_iso e.symm]
  cases e.symm x with
  | inl y => exact (UniformSubdivision.old_valency n y).trans_lt (G.property y)
  | inr z =>
    obtain ⟨a,i⟩ := z
    exact (UniformSubdivision.mid_valency n a i).trans_lt
      ((Cardinal.natCast_lt_aleph0 (n := 2)).trans_le hκ)

def corridorCappedGraph {κ : Cardinal.{z}} (n : ℕ) (H : CappedGraph κ) : CappedGraph κ :=
  ⟨corridorGraphCode n H.val,fun x => (corridorGraph_valency_le H.val.graph n x).trans_lt (H.property x)⟩

theorem weakValency_to_subdivision {κ : Cardinal.{z}} (hκ : ℵ₀ ≤ κ)
    (n : ℕ) {G H : GraphCode κ} (h : WeakValencyEmbedding G.graph H.graph) :
    InducedValencyEmbedding (subdivideGraphCode hκ n G).graph (subdivideGraphCode hκ n H).graph := by
  obtain ⟨f,hf,hv⟩ := h
  let e := UniformSubdivision.Weak.embedding f hf n
  let a := subdivideGraphCodeIso hκ n G
  let b := subdivideGraphCodeIso hκ n H
  refine ⟨b.toEmbedding.comp (e.comp a.symm.toEmbedding),fun x => ?_⟩
  exact (valency_iso a.symm x).trans
    ((UniformSubdivision.Weak.embedding_valency f hf hv n (a.symm x)).trans (valency_iso b _))

theorem subdivision_to_weakValency {κ : Cardinal.{z}} (hκ : ℵ₀ ≤ κ)
    (n : ℕ) {G H : GraphCode κ}
    (h : InducedValencyEmbedding (subdivideGraphCode hκ n G).graph H.graph) :
    WeakValencyEmbedding G.graph (corridorGraphCode (n+1) H).graph := by
  obtain ⟨f,hf⟩ := h
  let a := subdivideGraphCodeIso hκ n G
  let g := f.comp a.toEmbedding
  have hg : PreservesValency (UniformSubdivision.graph G.graph n) H.graph g :=
    fun x => (valency_iso a x).trans (hf (a x))
  exact ⟨corridorDecodedHom g hg,corridorDecodedHom_injective g hg,corridorDecodedHom_valency g hg⟩

/-- For every fixed positive length L=n+2, the two host transformations
preserve the same family budget q without any extra root factor.  The
first equivalence uses strictly capped hosts on both sides; the second
permits arbitrary κ-sized hosts.  P may be any chosen class of guests. -/
theorem uniform_subdivision_joint_weak_induced {κ : Cardinal.{z}} (hκ : ℵ₀ ≤ κ) (n : ℕ)
    {X : Type z} (P : X → GraphCode κ) (q : Cardinal.{z}) :
    (CofinalAt (fun x (H : CappedGraph κ) => WeakValencyEmbedding (P x).graph H.val.graph) q ↔
     CofinalAt (fun x (H : CappedGraph κ) =>
       InducedValencyEmbedding (subdivideGraphCode hκ n (P x)).graph H.val.graph) q) ∧
    (CofinalAt (fun x (H : GraphCode κ) => WeakValencyEmbedding (P x).graph H.graph) q ↔
     CofinalAt (fun x (H : GraphCode κ) =>
       InducedValencyEmbedding (subdivideGraphCode hκ n (P x)).graph H.graph) q) := by
  constructor
  · constructor
    · intro h
      exact cofinalAt_of_coding id (subdivideCappedGraph hκ n)
        (fun _ _ h => weakValency_to_subdivision hκ n h) q h
    · intro h
      exact cofinalAt_of_coding id (corridorCappedGraph (n+1))
        (fun _ _ h => subdivision_to_weakValency hκ n h) q h
  · constructor
    · intro h
      exact cofinalAt_of_coding id (subdivideGraphCode hκ n)
        (fun _ _ h => weakValency_to_subdivision hκ n h) q h
    · intro h
      exact cofinalAt_of_coding id (corridorGraphCode (n+1))
        (fun _ _ h => subdivision_to_weakValency hκ n h) q h

#print axioms weakValency_to_subdivision
#print axioms subdivision_to_weakValency
#print axioms uniform_subdivision_joint_weak_induced
end
end IU.Root

@[expose] public section
open scoped Cardinal
universe w
namespace IU.Root

variable {V W : Type w}

/-- The degree-two certificate itself bounds ambient distance, without
assuming the walk is simple or minimal. -/
theorem Through.edist_le {H : SimpleGraph W} {n : ℕ} {p v y : W}
    (h : Through H n p v y) (hAdj : H.Adj p v) :
    H.edist p y ≤ (↑(n+1) : ℕ∞) := by
  induction h with
  | stop p v =>
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr hAdj]
    simp
  | @step n p v w y hdeg hp hv hn rest ih =>
    calc
      _ ≤ H.edist p v + H.edist v y := SimpleGraph.edist_triangle
      _ ≤ 1 + (↑(n+1) : ℕ∞) := add_le_add (SimpleGraph.edist_eq_one_iff_adj.mpr hp).le (ih hv)
      _ = ↑(n+1+1) := by simp [Nat.cast_add,add_comm]

/-- Each decoded edge can be traversed by a walk of fixed length n+1.
The inequality holds globally, including disconnected vertices. -/
theorem corridorGraph_edist_bound (H : SimpleGraph W) (n : ℕ) (x y : W) :
    H.edist x y ≤ (corridorGraph H n).edist x y * ((n+1 : ℕ) : ℕ∞) := by
  have hWalk {x y : W} (p : (corridorGraph H n).Walk x y) :
      H.edist x y ≤ (p.length : ℕ∞) * ((n+1 : ℕ) : ℕ∞) := by
    induction p with
    | nil => simp
    | @cons x z y hx p ih =>
      obtain ⟨⟨⟨dest,a,ha⟩,he⟩⟩ := hx.2
      change dest = z at he
      subst dest
      calc
        _ ≤ H.edist x z + H.edist z y := SimpleGraph.edist_triangle
        _ ≤ ((n+1 : ℕ) : ℕ∞) + (p.length : ℕ∞)*((n+1 : ℕ) : ℕ∞) :=
          add_le_add (ha.edist_le a.property) ih
        _ = ((SimpleGraph.Walk.cons hx p).length : ℕ∞) * ((n+1 : ℕ) : ℕ∞) := by
          simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
  by_cases h : (corridorGraph H n).Reachable x y
  · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
    rw [← hp]
    exact hWalk p
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h,ENat.top_mul (by simp)]
    exact le_top

theorem weakHom_edist_le {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (x y : V) :
    H.edist (f x) (f y) ≤ G.edist x y := by
  by_cases h : G.Reachable x y
  · obtain ⟨p,hp⟩ := h.exists_walk_length_eq_edist
    rw [← hp,← SimpleGraph.Walk.length_map f p]
    exact (p.map f).edist_le
  · rw [SimpleGraph.edist_eq_top_of_not_reachable h]
    exact le_top

/-- A metric embedding of the subdivision cannot suffer the adjacency
loss of the weak decoder. The same decoder now preserves all distances
of the base: global host shortcuts would shorten the subdivided image. -/
theorem corridorDecodedHom_isometric {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (f : UniformSubdivision.graph G n ↪g H)
    (hv : PreservesValency (UniformSubdivision.graph G n) H f)
    (hi : PreservesEDist (UniformSubdivision.graph G n) H f) :
    PreservesEDist G (corridorGraph H (n+1)) (corridorDecodedHom f hv) := by
  intro x y
  let g := corridorDecodedHom f hv
  apply le_antisymm (weakHom_edist_le g x y)
  have hh := corridorGraph_edist_bound H (n+1) (g x) (g y)
  change H.edist (f (.inl x)) (f (.inl y)) ≤ _ at hh
  rw [hi,UniformSubdivision.edist_old] at hh
  rw [mul_comm (G.edist x y),mul_comm ((corridorGraph H (n+1)).edist (g x) (g y))] at hh
  exact (ENat.mul_le_mul_left_iff (by simp : ((n+2 : ℕ) : ℕ∞) ≠ 0)
    (by simp : ((n+2 : ℕ) : ℕ∞) ≠ ⊤)).mp hh

def corridorDecodedIsoEmbedding {G : SimpleGraph V} {H : SimpleGraph W} {n : ℕ}
    (f : UniformSubdivision.graph G n ↪g H)
    (hv : PreservesValency (UniformSubdivision.graph G n) H f)
    (hi : PreservesEDist (UniformSubdivision.graph G n) H f) :
    G ↪g corridorGraph H (n+1) where
  toFun := corridorDecodedHom f hv
  inj' := corridorDecodedHom_injective f hv
  map_rel_iff' := by
    intro x y
    change (corridorGraph H (n+1)).Adj (corridorDecodedHom f hv x) (corridorDecodedHom f hv y) ↔ G.Adj x y
    rw [← SimpleGraph.edist_eq_one_iff_adj,← SimpleGraph.edist_eq_one_iff_adj,
      corridorDecodedHom_isometric f hv hi x y]

end IU.Root

@[expose] public section
open scoped Cardinal
universe t
namespace IU.Root
noncomputable section

def MetricValencyEmbedding {V W : Type t} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ f : G ↪g H, PreservesValency G H f ∧ PreservesEDist G H f

theorem metricValency_to_subdivision {κ : Cardinal.{t}} (hκ : ℵ₀ ≤ κ)
    (n : ℕ) {G H : GraphCode κ} (h : MetricValencyEmbedding G.graph H.graph) :
    MetricValencyEmbedding (subdivideGraphCode hκ n G).graph (subdivideGraphCode hκ n H).graph := by
  obtain ⟨f,hv,hd⟩ := h
  let e := UniformSubdivision.embedding f n
  let a := subdivideGraphCodeIso hκ n G
  let b := subdivideGraphCodeIso hκ n H
  refine ⟨b.toEmbedding.comp (e.comp a.symm.toEmbedding),fun x => ?_,fun x y => ?_⟩
  · exact (valency_iso a.symm x).trans
      ((UniformSubdivision.embedding_valency f hv n (a.symm x)).trans (valency_iso b _))
  · exact (preservesEDist_of_iso b _ _).trans
      ((UniformSubdivision.embedding_isometric f hd n (a.symm x) (a.symm y)).trans
        (preservesEDist_of_iso a.symm x y))

theorem subdivision_to_metricValency {κ : Cardinal.{t}} (hκ : ℵ₀ ≤ κ)
    (n : ℕ) {G H : GraphCode κ}
    (h : MetricValencyEmbedding (subdivideGraphCode hκ n G).graph H.graph) :
    MetricValencyEmbedding G.graph (corridorGraphCode (n+1) H).graph := by
  obtain ⟨f,hf,hd⟩ := h
  let a := subdivideGraphCodeIso hκ n G
  let g := f.comp a.toEmbedding
  have hg : PreservesValency (UniformSubdivision.graph G.graph n) H.graph g :=
    fun x => (valency_iso a x).trans (hf (a x))
  have hi : PreservesEDist (UniformSubdivision.graph G.graph n) H.graph g :=
    fun x y => (hd (a x) (a y)).trans (preservesEDist_of_iso a x y)
  exact ⟨corridorDecodedIsoEmbedding g hg hi,
    corridorDecodedHom_valency g hg,corridorDecodedHom_isometric g hg hi⟩

/-- Isometry survives decoding too, provided it was part of the hypothesis.
This contrasts with the induced-only equivalence: that one decodes to
weak base maps, not to base nonedge reflection. -/
theorem uniform_subdivision_joint_metric {κ : Cardinal.{t}} (hκ : ℵ₀ ≤ κ) (n : ℕ)
    {X : Type t} (P : X → GraphCode κ) (q : Cardinal.{t}) :
    (CofinalAt (fun x (H : CappedGraph κ) => MetricValencyEmbedding (P x).graph H.val.graph) q ↔
     CofinalAt (fun x (H : CappedGraph κ) =>
       MetricValencyEmbedding (subdivideGraphCode hκ n (P x)).graph H.val.graph) q) ∧
    (CofinalAt (fun x (H : GraphCode κ) => MetricValencyEmbedding (P x).graph H.graph) q ↔
     CofinalAt (fun x (H : GraphCode κ) =>
       MetricValencyEmbedding (subdivideGraphCode hκ n (P x)).graph H.graph) q) := by
  constructor
  · constructor
    · intro h
      exact cofinalAt_of_coding id (subdivideCappedGraph hκ n)
        (fun _ _ h => metricValency_to_subdivision hκ n h) q h
    · intro h
      exact cofinalAt_of_coding id (corridorCappedGraph (n+1))
        (fun _ _ h => subdivision_to_metricValency hκ n h) q h
  · constructor
    · intro h
      exact cofinalAt_of_coding id (subdivideGraphCode hκ n)
        (fun _ _ h => metricValency_to_subdivision hκ n h) q h
    · intro h
      exact cofinalAt_of_coding id (corridorGraphCode (n+1))
        (fun _ _ h => subdivision_to_metricValency hκ n h) q h

#print axioms corridorDecodedHom_isometric
#print axioms uniform_subdivision_joint_metric

end
end IU.Root
