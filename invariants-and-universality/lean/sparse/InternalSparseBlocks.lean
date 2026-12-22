module
public import OrdinarySparseBlocks

@[expose] public section
open scoped Cardinal
universe u
namespace IU.Root.BlockIncidence.InternalSparse

open SimpleGraph SimpleGraph.Walk
variable {V B : Type u} (S : System V B)

theorem simplex_incidence_path {b : B} {x y : V}
    (hx : x ∈ S.members b) (hy : y ∈ S.members b) (hne : x ≠ y) :
    (Walk.cons (S.pointPiece hx) (.cons (S.pointPiece hy).symm .nil)).IsPath := by
  simp [Walk.isPath_def,hne]

/-- In a cycle-free system, any simple global path joining two distinct
members of a piece stays entirely in that piece. -/
theorem path_stays_in_piece (hS : CycleFree S.incidence) {b : B} {x y : V}
    (hx : x ∈ S.members b) (hy : y ∈ S.members b) (hne : x ≠ y)
    (p : S.graph.Walk x y) (hp : p.IsPath) :
    ∀ e ∈ p.edges, e ∈ (S.piece b).edgeSet := by
  obtain ⟨t,c,rfl⟩ := Chunks.of_isPath p hp
  let q := Walk.cons (S.pointPiece hx) (.cons (S.pointPiece hy).symm .nil)
  have hq : q.IsPath := simplex_incidence_path S hx hy hne
  have he := hS.unique_walk_path c.skeleton q (c.skeleton_path hS) hq
  cases c with
  | nil => exact (hne rfl).elim
  | @cons x' z y' t d r hnr hx' hz' rem hd =>
    have hbd : d = b := Sum.inr.inj (congrArg Walk.snd he)
    subst d
    have hlen := congrArg Walk.length he
    simp only [Chunks.skeleton,Walk.length_cons,Walk.length_nil,q] at hlen
    cases rem with
    | nil =>
      intro e h
      have hm : e ∈ r.edges := by
        simpa [Chunks.flatten,edges_mapLe_eq_edges] using h
      exact r.edges_subset_edgeSet hm
    | cons =>
      simp [Chunks.skeleton,Walk.length_cons] at hlen

theorem tag_unique (hS : CycleFree S.incidence) {b d : B} {x y : V}
    (hne : x ≠ y) (hxb : x ∈ S.members b) (hyb : y ∈ S.members b)
    (hxd : x ∈ S.members d) (hyd : y ∈ S.members d) : b = d := by
  have h := hS.unique_walk_path _ _ (simplex_incidence_path S hxb hyb hne)
    (simplex_incidence_path S hxd hyd hne)
  exact Sum.inr.inj (congrArg Walk.snd h)

theorem exists_unique_edge_piece (hS : CycleFree S.incidence)
    (e : S.graph.edgeSet) : ∃! b, e.val ∈ (S.piece b).edgeSet := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | hf x y =>
    have he' : S.graph.Adj x y := he
    obtain ⟨b,hb⟩ := iSup_adj.mp he'
    refine ⟨b,hb,fun d hd => ?_⟩
    have hd' : (S.piece d).Adj x y := hd
    exact tag_unique S hS he'.ne (S.supported hd').1 (S.supported hd').2 (S.supported hb).1 (S.supported hb).2

theorem cycle_stays_in_piece (hS : CycleFree S.incidence) {v : V}
    (p : S.graph.Walk v v) (hp : p.IsCycle) :
    ∃ b, ∀ e ∈ p.edges, e ∈ (S.piece b).edgeSet := by
  cases p with
  | nil => exact (not_isCycle_nil hp).elim
  | @cons x y _ h q =>
    obtain ⟨b,hb⟩ := iSup_adj.mp h
    have hq : q.IsPath := by
      have hp' := hp.isPath_tail
      rw [tail_cons] at hp'
      exact (isPath_copy q _ _).mp hp'
    refine ⟨b,?_⟩
    intro e he
    simp only [edges_cons,List.mem_cons] at he
    rcases he with rfl|he
    · exact hb
    · exact path_stays_in_piece S hS (S.supported hb).2 (S.supported hb).1 h.ne.symm q hq e he

noncomputable def edgePiece (hS : CycleFree S.incidence) (e : S.graph.edgeSet) : B :=
  (exists_unique_edge_piece S hS e).choose

theorem edgePiece_spec (hS : CycleFree S.incidence) (e : S.graph.edgeSet) :
    e.val ∈ (S.piece (edgePiece S hS e)).edgeSet :=
  (exists_unique_edge_piece S hS e).choose_spec.1

theorem edgePiece_eq (hS : CycleFree S.incidence) (e : S.graph.edgeSet)
    {b : B} (h : e.val ∈ (S.piece b).edgeSet) : edgePiece S hS e = b :=
  ((exists_unique_edge_piece S hS e).choose_spec.2 b h).symm

theorem eqvGen_edgePiece (hS : CycleFree S.incidence) {e f : S.graph.edgeSet}
    (h : Relation.EqvGen (OrdinaryBlocks.CommonCycle S.graph) e f) :
    edgePiece S hS e = edgePiece S hS f := by
  induction h with
  | rel e f h =>
    obtain ⟨_,p,hp,he,hf⟩ := h
    obtain ⟨b,hb⟩ := cycle_stays_in_piece S hS p hp
    exact (edgePiece_eq S hS e (hb _ he)).trans (edgePiece_eq S hS f (hb _ hf)).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

theorem ordinary_piece_eq_edgePiece (hS : CycleFree S.incidence) (e : S.graph.edgeSet)
    (hn : OrdinaryBlocks.Nonseparable (S.piece (edgePiece S hS e))) :
    OrdinaryBlocks.piece S.graph (OrdinaryBlocks.tag S.graph e) = S.piece (edgePiece S hS e) := by
  have hle : OrdinaryBlocks.piece S.graph (OrdinaryBlocks.tag S.graph e) ≤ S.piece (edgePiece S hS e) := by
    intro x y h
    obtain ⟨h,ht⟩ := h
    let f : S.graph.edgeSet := ⟨s(x,y),h⟩
    have heq := eqvGen_edgePiece S hS ((OrdinaryBlocks.tag_eq_iff S.graph).mp ht)
    have hf := edgePiece_spec S hS f
    rwa [heq] at hf
  apply hle.antisymm
  obtain ⟨e,he⟩ := e
  induction e using Sym2.inductionOn with
  | hf x y =>
    exact OrdinaryBlocks.nonseparable_le_piece S.graph (S.piece_le _) hn
      (edgePiece_spec S hS ⟨s(x,y),he⟩)

theorem nonseparable_piece_maximal (hS : CycleFree S.incidence) (b : B)
    (hn : OrdinaryBlocks.Nonseparable (S.piece b)) :
    OrdinaryBlocks.IsMaximalBlock S.graph (S.piece b) := by
  obtain ⟨x,y,h⟩ := hn.hasEdge
  let e : S.graph.edgeSet := ⟨s(x,y),S.piece_le _ h⟩
  have he := edgePiece_eq S hS e h
  have hn' : OrdinaryBlocks.Nonseparable (S.piece (edgePiece S hS e)) := he.symm ▸ hn
  rw [← he,← ordinary_piece_eq_edgePiece S hS e hn']
  exact OrdinaryBlocks.piece_maximal S.graph _

/-- Certification of actual maximal blocks of an unfolded graph. The proof
does not merely certify the tags or a chosen decomposition. -/
theorem maximal_iff_system_piece (hS : CycleFree S.incidence)
    (hn : ∀ b, OrdinaryBlocks.Nonseparable (S.piece b)) (H : SimpleGraph V) :
    OrdinaryBlocks.IsMaximalBlock S.graph H ↔ ∃! b, H = S.piece b := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := (OrdinaryBlocks.maximal_iff_piece S.graph H).mp h
    obtain ⟨e,rfl⟩ := OrdinaryBlocks.tag_representative S.graph i
    have he := ordinary_piece_eq_edgePiece S hS e (hn _)
    refine ⟨edgePiece S hS e,he,?_⟩
    intro d hd
    have hspec := edgePiece_spec S hS e
    rw [← he,hd] at hspec
    exact (edgePiece_eq S hS e hspec).symm
  · rintro ⟨b,rfl,_⟩
    exact nonseparable_piece_maximal S hS b (hn b)

#print axioms path_stays_in_piece
#print axioms maximal_iff_system_piece


section CompletedPiece
variable {U : Type u} (K : SimpleGraph U)

/-- The printed completion rejoins the old vertices to a fresh countably
infinite complete graph and changes no old-old edge. -/
def completePiece : SimpleGraph (U ⊕ ℕ) where
  Adj
    | .inl x, .inl y => K.Adj x y
    | .inl _, .inr _ | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm.symm := by
    rintro (x|i) (y|j) h
    · exact (show K.Adj x y from h).symm
    · trivial
    · trivial
    · exact Ne.symm h
  loopless.irrefl := by
    rintro (x|i) h
    · exact K.loopless.irrefl x h
    · exact h rfl

def oldInCompleted : K ↪g completePiece K where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

def slotIndex : U ⊕ ℕ → ℕ := Sum.elim (fun _ => 0) id

theorem adj_completed_hub (x : U ⊕ ℕ) (n : ℕ) (h : slotIndex x < n) :
    (completePiece K).Adj x (.inr n) := by
  cases x with
  | inl x => trivial
  | inr i => exact h.ne

theorem completed_hub_ne (x : U ⊕ ℕ) (n : ℕ) (h : slotIndex x < n) :
    (Sum.inr n : U ⊕ ℕ) ≠ x := by
  intro he
  exact h.ne (congrArg slotIndex he).symm

theorem completePiece_infinite_min_degree (x : U ⊕ ℕ) :
    ℵ₀ ≤ valency (completePiece K) x := by
  let f : ℕ → (completePiece K).neighborSet x :=
    fun i => ⟨.inr (slotIndex x + (i + 1)), adj_completed_hub K x _ (by omega)⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := Sum.inr.inj (congrArg Subtype.val h)
    change slotIndex x + (i + 1) = slotIndex x + (j + 1) at he
    omega
  have he := Cardinal.lift_mk_le_lift_mk_of_injective hf
  simpa only [valency,Cardinal.mk_nat,Cardinal.lift_aleph0,Cardinal.lift_uzero] using he

theorem completePiece_support : (completePiece K).support = Set.univ := by
  ext x
  exact ⟨fun _ => trivial, fun _ => ⟨.inr (slotIndex x + 1),adj_completed_hub K x _ (by omega)⟩⟩

theorem completePiece_diameter (x y : U ⊕ ℕ) : (completePiece K).edist x y ≤ 2 := by
  let n := max (slotIndex x) (slotIndex y) + 1
  have hx := adj_completed_hub K x n (by dsimp [n]; omega)
  have hy := adj_completed_hub K y n (by dsimp [n]; omega)
  let p : (completePiece K).Walk x y := Walk.cons hx (.cons hy.symm .nil)
  exact p.edist_le

theorem completePiece_nonseparable : OrdinaryBlocks.Nonseparable (completePiece K) := by
  refine ⟨⟨.inr 0,.inr 1,show (0 : ℕ) ≠ 1 by decide⟩,?_,?_⟩
  · intro x y _ _
    exact reachable_of_edist_ne_top ((completePiece_diameter K x y).trans_lt (by decide)).ne
  · intro x y z _ _ hxz hyz
    let n := max (max (slotIndex x) (slotIndex y)) (slotIndex z) + 1
    have hnx : slotIndex x < n := by dsimp [n]; omega
    have hny : slotIndex y < n := by dsimp [n]; omega
    have hnz : slotIndex z < n := by dsimp [n]; omega
    have hz := completed_hub_ne z n hnz
    exact (show (OrdinaryBlocks.restrictEdges (completePiece K) (· ≠ z)).Adj x (.inr n)
      from ⟨adj_completed_hub K x n hnx,hxz,hz⟩).reachable.trans
      (show (OrdinaryBlocks.restrictEdges (completePiece K) (· ≠ z)).Adj (.inr n) y
      from ⟨(adj_completed_hub K y n hny).symm,hz,hyz⟩).reachable

theorem completePiece_size_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hU : Cardinal.mk U < κ) : Cardinal.mk (U ⊕ ℕ) < κ := by
  rw [Cardinal.mk_sum,Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0]
  rw [Cardinal.add_eq_max' le_rfl]
  exact max_lt hU hκ

theorem completePiece_strict_cap {κ : Cardinal.{u}} (hκ : ℵ₀ < κ)
    (hU : Cardinal.mk U < κ) (x : U ⊕ ℕ) : valency (completePiece K) x < κ :=
  (Cardinal.mk_subtype_le _).trans_lt (completePiece_size_lt (U := U) hκ hU)

theorem oldInCompleted_isometric (hTwo : ∀ x y : U, K.edist x y ≤ 2) :
    PreservesEDist K (completePiece K) (oldInCompleted K) := by
  intro x y
  change (completePiece K).edist (.inl x) (.inl y) = K.edist x y
  apply le_antisymm
  · have hd := hTwo x y
    have hfinite : K.edist x y ≠ ⊤ := (hd.trans_lt (by decide)).ne
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top hfinite
    have hm := (p.map (oldInCompleted K).toHom).edist_le
    change (completePiece K).edist (.inl x) (.inl y) ≤ ((p.map (oldInCompleted K).toHom).length : ℕ∞) at hm
    rwa [length_map,hp] at hm
  · have hfinite : (completePiece K).edist (.inl x) (.inl y) ≠ ⊤ :=
      ((completePiece_diameter K (.inl x) (.inl y)).trans_lt (by decide)).ne
    obtain ⟨p,hp⟩ := exists_walk_of_edist_ne_top hfinite
    change K.edist x y ≤ (completePiece K).edist (.inl x) (.inl y)
    rw [← hp]
    by_cases h₀ : p.length = 0
    · have hxy : Sum.inl (β := ℕ) x = Sum.inl y :=
        (length_eq_zero_iff.mp h₀).eq
      rw [h₀,Nat.cast_zero,Sum.inl.inj hxy,edist_self]
    by_cases h₁ : p.length = 1
    · have hxy : K.Adj x y := p.adj_of_length_eq_one h₁
      rw [h₁,Nat.cast_one,edist_eq_one_iff_adj.mpr hxy]
    have h₂ : (2 : ℕ∞) ≤ p.length := by
      exact_mod_cast (show 2 ≤ p.length by omega)
    exact (hTwo x y).trans h₂

#print axioms completePiece_nonseparable
#print axioms completePiece_infinite_min_degree
#print axioms completePiece_strict_cap
#print axioms oldInCompleted_isometric

end CompletedPiece


section UnfoldedPiece
open Unfold Unfold.History

variable (T : System V B) (root : V) (b : PieceCopy T root)

/-- Not just a degree injection: each unfolded piece is precisely the
original local graph, by the star bijection at its piece history. -/
noncomputable def copiedPieceIso :
    (((copiedSystem T root).piece b).induce ((copiedSystem T root).members b)) ≃g
      ((T.piece (pieceOrigin T root b)).induce (T.members (pieceOrigin T root b))) := by
  let f (p : (copiedSystem T root).members b) : T.members (pieceOrigin T root b) := by
    refine ⟨pointOrigin T root p.val,?_⟩
    have h : (History.graph T.incidence (.inl root)).Adj p.val.val b.val := p.property
    have h' := (History.projection T.incidence (.inl root)).map_adj h
    rw [show (History.projection T.incidence (.inl root)) p.val.val = p.val.val.head from rfl,
        show (History.projection T.incidence (.inl root)) b.val = b.val.head from rfl,
        pointOrigin_spec T root p.val,pieceOrigin_spec T root b] at h'
    exact h'
  have hf : Function.Injective f := by
    intro p q h
    have hs := congrArg Subtype.val h
    have hp : (History.graph T.incidence (.inl root)).Adj b.val p.val.val := p.property.symm
    have hq : (History.graph T.incidence (.inl root)).Adj b.val q.val.val := q.property.symm
    have he : p.val.val.head = q.val.val.head :=
      (pointOrigin_spec T root p.val).trans
        ((congrArg Sum.inl hs).trans (pointOrigin_spec T root q.val).symm)
    exact Subtype.ext (Subtype.ext (congrArg
      (fun r : (History.graph T.incidence (.inl root)).neighborSet b.val => r.val)
      (History.star_endpoint_injective b.val (a₁ := ⟨p.val.val,hp⟩) (a₂ := ⟨q.val.val,hq⟩) he)))
  have hv : Function.Surjective f := by
    intro x
    have he : T.incidence.Adj b.val.head (.inl x.val) := by
      rw [pieceOrigin_spec T root b]
      exact x.property
    obtain ⟨p,hp⟩ := History.star_endpoint_surjective b.val ⟨.inl x.val,he⟩
    let q : PointCopy T root := ⟨p.val,⟨x.val,hp⟩⟩
    let y : (copiedSystem T root).members b := ⟨q,by
      change (History.graph T.incidence (.inl root)).Adj p.val b.val
      exact p.property.symm⟩
    exact ⟨y,Subtype.ext (Sum.inl.inj ((pointOrigin_spec T root q).symm.trans hp))⟩
  refine ⟨Equiv.ofBijective f ⟨hf,hv⟩,?_⟩
  intro p q
  change (T.piece (pieceOrigin T root b)).Adj (f p).val (f q).val ↔ _
  exact ⟨fun h => ⟨p.property,q.property,h⟩, fun h => h.2.2⟩

theorem copiedPiece_size_eq :
    Cardinal.mk ((copiedSystem T root).members b) = Cardinal.mk (T.members (pieceOrigin T root b)) :=
  Cardinal.mk_congr (copiedPieceIso T root b).toEquiv

#print axioms copiedPieceIso
#print axioms copiedPiece_size_eq

/-- The external all-start pool is not itself an internal connected host
whenever its input has two distinct possible starts. -/
theorem allStart_not_connected (T : System V B) {x y : V} (hxy : x ≠ y) :
    ¬ (allStartGraph T).Connected := by
  have root_same_of_walk {p q : Σ z : V, PointCopy T z} (w : (allStartGraph T).Walk p q) :
      p.1 = q.1 := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact h.choose.trans ih
  let xb : PointCopy T x := ⟨History.bottom T.incidence (.inl x),⟨x,rfl⟩⟩
  let yb : PointCopy T y := ⟨History.bottom T.incidence (.inl y),⟨y,rfl⟩⟩
  intro h
  obtain ⟨p⟩ := h ⟨x,xb⟩ ⟨y,yb⟩
  exact hxy (root_same_of_walk p)

#print axioms allStart_not_connected

end UnfoldedPiece

end IU.Root.BlockIncidence.InternalSparse

