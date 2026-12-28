import SharpNativeParserFrame
import SharpGroundRootedParserBounded
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12000000
open IU16410 IU16410.ZFCModel
open IU11121.Forcing IU11121.Extension
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets}
variable {S : Set V.obj}

theorem sharp_literal_root_read (V : ZFCModel.{0}) (e k i t x : V.obj) :
    sharpRootRead V t (V.ordered (V.ordered e k) i) x ↔ sharpTagAt V e t i x := by
  constructor
  · rintro ⟨e',k',i',p,rfl,eq,h⟩
    obtain ⟨eq',rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
    exact h
  · intro h
    exact ⟨_,_,_,_,rfl,rfl,h⟩

theorem sharp_literal_child_read (V : ZFCModel.{0}) (e k i t q : V.obj) :
    sharpChildRead V t (V.ordered (V.ordered e k) i) q ↔
      ∃ x, q = V.ordered (V.ordered e k) x ∧ sharpTagAt V e t i x := by
  constructor
  · rintro ⟨e',k',i',x,p,rfl,eq,h,rd⟩
    obtain ⟨eq',rfl⟩ := ordered_inj (M := V) eq
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq'
    exact ⟨x,h,rd⟩
  · rintro ⟨x,eq,rd⟩
    exact ⟨_,_,_,x,_,rfl,rfl,eq,rd⟩

/-- Build the actual model-coded relation pairing the new rooted code
with its recovered ground rooted code and mount all five atom reads
and all three child matches at one common internal finite bound. -/
theorem sharp_actual_root_frame_match (M : Presentation O) (g : Generic O S)
    {U Par : V.obj}
    (N : SharpTruthFrame (extension M g) (check M g U) (check M g Par))
    (G : SharpTruthFrame V U Par)
    {p : (extension M g).obj} {p₀ : V.obj}
    (ns : sharpLiteralSyntax (extension M g) p N.C N.EL N.ER N.ML N.MR N.Mk N.Fl N.Fr N.Bdy)
    (gs : sharpLiteralSyntax V p₀ G.C G.EL G.ER G.ML G.MR G.Mk G.Fl G.Fr G.Bdy)
    {e k : (extension M g).obj} {e₀ k₀ C b : V.obj}
    (nc : ∀ u, V.mem u C → (extension M g).mem
      ((extension M g).ordered ((extension M g).ordered e k) (check M g u)) N.C)
    (gc : ∀ u, V.mem u C → V.mem (V.ordered (V.ordered e₀ k₀) u) G.C)
    (cb : V.sub C b) (hb : V.mem b V.omega)
    (reads : ∀ t u v, V.mem t V.omega → V.mem u C → V.mem v V.omega →
      (sharpTagAt V e₀ t u v ↔ sharpTagAt (extension M g) e
        (check M g t) (check M g u) (check M g v)))
    (bounds : ∀ t u v, V.mem u C → sharpTagAt (extension M g) e
      (check M g t) (check M g u) (check M g v) → V.mem v b)
    (closed : ∀ t u v, V.mem u C → sharpTagAt V e₀ t u v →
      V.mem t (sharpChildrenTags V) → V.mem v C) :
    ∃ R, SharpFrameMatch (extension M g) N (sharp_check_frame M g G) R (check M g b) ∧
      ∀ u, V.mem u C → (extension M g).atPair R
        ((extension M g).ordered ((extension M g).ordered e k) (check M g u))
        (check M g (V.ordered (V.ordered e₀ k₀) u)) := by
  let E := extension M g
  let j := check M g
  let J := sharp_check_frame M g G
  let raw := E.ordered e k
  let raw₀ := j (V.ordered e₀ k₀)
  let ncode (u : V.obj) := E.ordered raw (j u)
  let ocode (u : V.obj) := V.ordered (V.ordered e₀ k₀) u
  rcases ns with ⟨np,nspec,nel,ner,nml,nmr,nmk,nfl,nfr,nb⟩
  rcases gs with ⟨_,_,gel,ger,gml,gmr,gmk,gfl,gfr,gb⟩
  have oldNat (x : E.obj) (h : E.mem x E.omega) : ∃ y, V.mem y V.omega ∧ j y = x :=
    ((extension_spec M g).1 _ _).mp h
  have inNat (x : V.obj) (h : V.mem x V.omega) : E.mem (j x) E.omega :=
    (sharp_ground_membership M g _ _).mpr h
  have oldCode (u : V.obj) : j (ocode u) = E.ordered raw₀ (j u) :=
    sharp_check_ordered M g _ _
  obtain ⟨R,rr⟩ := E.relate N.C J.C (push (j C) (push raw (E.env raw₀)))
    (fun s => ∃ u, E.mem u (s 2) ∧ s 0 = E.ordered (s 3) u ∧
      s 1 = E.ordered (s 4) u) (by int16410)
  change E.Rel N.C J.C R (fun p q => ∃ u, E.mem u (j C) ∧ p = E.ordered raw u ∧
    q = E.ordered raw₀ u) at rr
  have pair (u : V.obj) (h : V.mem u C) : E.atPair R (ncode u) (j (ocode u)) :=
    (rr.2 _ _ (nc u h) ((sharp_ground_membership M g _ _).mpr (gc u h))).mpr
      ⟨j u,(sharp_ground_membership M g _ _).mpr h,rfl,oldCode u⟩
  have split (x y : E.obj) (h : E.atPair R x y) :
      ∃ u, V.mem u C ∧ x = ncode u ∧ y = j (ocode u) := by
    obtain ⟨hx,hy⟩ := sharp_rel_bound_cross rr h
    obtain ⟨u,hu,ex,ey⟩ := (rr.2 _ _ hx hy).mp h
    obtain ⟨v,hv,rfl⟩ := ((extension_spec M g).1 _ _).mp hu
    exact ⟨v,hv,ex,ey.trans (oldCode v).symm⟩
  have atom (t : Nat) (F : E.obj) (F₀ : V.obj)
      (f : E.Rel N.C E.omega F (sharpRootRead E (sharpTag E t)))
      (f₀ : V.Rel G.C V.omega F₀ (sharpRootRead V (sharpTag V t))) (u : V.obj)
      (hu : V.mem u C) (y : E.obj) :
      E.atPair F (ncode u) y ↔ E.atPair (j F₀) (j (ocode u)) y := by
    have mid (v : V.obj) (hv : V.mem v V.omega) :
        E.atPair F (ncode u) (j v) ↔ V.atPair F₀ (ocode u) v := by
      refine (f.2 _ _ (nc u hu) (inNat v hv)).trans ?_
      refine (sharp_literal_root_read E _ _ _ _ _).trans ?_
      rw [← sharp_ground_tag M g]
      exact ((reads _ _ _ (sharp_tag_natural V t) hu hv).symm).trans
        ((sharp_literal_root_read V _ _ _ _ _).symm.trans (f₀.2 _ _ (gc u hu) hv).symm)
    constructor
    · intro hy
      obtain ⟨v,hv,rfl⟩ := oldNat y (sharp_rel_bound_cross f hy).2
      exact (old_edge M g _ _ _).mpr ((mid _ hv).mp hy)
    · intro hy
      obtain ⟨v,e,rfl⟩ := sharp_old_edge_target M g F₀ (ocode u) y hy
      exact (mid _ (sharp_rel_bound_cross f₀ e).2).mpr e
  have child (t : Nat) (F : E.obj) (F₀ : V.obj)
      (f : E.Rel N.C N.C F (sharpChildRead E (sharpTag E t)))
      (f₀ : V.Rel G.C G.C F₀ (sharpChildRead V (sharpTag V t)))
      (tag : V.mem (sharpTag V t) (sharpChildrenTags V)) :
      sharpCodeChildMatch E R N.C J.C F (j F₀) := by
    constructor
    · intro x y z r edge
      obtain ⟨u,hu,rfl,rfl⟩ := split x y r
      obtain ⟨v,eq,read⟩ := (sharp_literal_child_read E _ _ _ _ _).mp
        ((f.2 _ _ (nc u hu) (sharp_rel_bound_cross f edge).2).mp edge)
      have vω : E.mem v E.omega := by
        obtain ⟨_,_,i',_,_,iv,e',_,_⟩ :=
          (nspec z).mp (sharp_rel_bound_cross f edge).2
        have vi := (ordered_inj (M := E) (eq.symm.trans e')).2
        exact vi.symm ▸ iv
      obtain ⟨v₀,v₀ω,rfl⟩ := oldNat v vω
      change sharpTagAt E e (sharpTag E t) (j u) (j v₀) at read
      rw [← sharp_ground_tag M g] at read
      have read₀ := (reads _ _ _ (sharp_tag_natural V t) hu v₀ω).mpr read
      have vc := closed _ _ _ hu read₀ tag
      refine ⟨j (ocode v₀),(sharp_ground_membership M g _ _).mpr (gc _ vc),?_,eq.symm ▸ pair _ vc⟩
      apply (old_edge M g _ _ _).mpr
      exact (f₀.2 _ _ (gc _ hu) (gc _ vc)).mpr
        ((sharp_literal_child_read V _ _ _ _ _).mpr ⟨v₀,rfl,read₀⟩)
    · intro x y z r edge
      obtain ⟨u,hu,rfl,rfl⟩ := split x y r
      obtain ⟨v,ev,rfl⟩ := sharp_old_edge_target M g F₀ (ocode u) z edge
      obtain ⟨v₀,rfl,rr₀⟩ := (sharp_literal_child_read V _ _ _ _ _).mp
        ((f₀.2 _ _ (gc _ hu) (sharp_rel_bound_cross f₀ ev).2).mp ev)
      have vc := closed _ _ _ hu rr₀ tag
      have vω := V.omega_ord.1 _ hb _ (cb _ vc)
      have rd := (reads _ _ _ (sharp_tag_natural V t) hu vω).mp rr₀
      rw [sharp_ground_tag M g] at rd
      exact ⟨ncode v₀,nc _ vc,(f.2 _ _ (nc _ hu) (nc _ vc)).mpr
        ((sharp_literal_child_read E _ _ _ _ _).mpr ⟨j v₀,rfl,rd⟩),pair _ vc⟩
  refine ⟨R,⟨inNat b hb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,pair⟩
  · intro x y h i
    obtain ⟨u,hu,rfl,rfl⟩ := split x y h
    exact atom 0 _ _ nel gel _ hu i
  · intro x y h i
    obtain ⟨u,hu,rfl,rfl⟩ := split x y h
    exact atom 1 _ _ ner ger _ hu i
  · intro x y h i
    obtain ⟨u,hu,rfl,rfl⟩ := split x y h
    exact atom 2 _ _ nml gml _ hu i
  · intro x y h i
    obtain ⟨u,hu,rfl,rfl⟩ := split x y h
    exact atom 3 _ _ nmr gmr _ hu i
  · intro x y h i
    obtain ⟨u,hu,rfl,rfl⟩ := split x y h
    exact atom 4 _ _ nmk gmk _ hu i
  · intro x y h i a
    obtain ⟨u,hu,rfl,rfl⟩ := split x y h
    have read (t : Nat) (F : E.obj)
        (f : E.Rel N.C E.omega F (sharpRootRead E (sharpTag E t)))
        (r : E.atPair F (ncode u) i) : E.mem i (j b) := by
      obtain ⟨v,hv,rfl⟩ := oldNat i (sharp_rel_bound_cross f r).2
      have a' := (sharp_literal_root_read E _ _ _ _ _).mp ((f.2 _ _ (nc u hu) (inNat v hv)).mp r)
      rw [← sharp_ground_tag M g] at a'
      exact (sharp_ground_membership M g _ _).mpr (bounds _ _ _ hu a')
    rcases a with a|a|a|a|a
    · exact read 0 _ nel a
    · exact read 1 _ ner a
    · exact read 2 _ nml a
    · exact read 3 _ nmr a
    · exact read 4 _ nmk a
  · exact child 5 _ _ nfl gfl (sharp_child_tags V).1
  · exact child 6 _ _ nfr gfr (sharp_child_tags V).2.1
  · exact child 7 _ _ nb gb (sharp_child_tags V).2.2

end IU13B2.Dyadic.InternalTree.Loom
