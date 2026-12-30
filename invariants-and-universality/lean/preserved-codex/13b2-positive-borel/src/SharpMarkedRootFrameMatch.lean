import SharpMarkedInnerTruthFrame
import SharpRootFrameMatching
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Par : V.obj}

structure SharpFrameRootSyntax (G : SharpTruthFrame V U Par) : Prop where
  index : ∀ e k i, V.mem (V.ordered (V.ordered e k) i) G.C → V.mem i V.omega
  el : V.Rel G.C V.omega G.EL (sharpRootRead V (sharpTag V 0))
  er : V.Rel G.C V.omega G.ER (sharpRootRead V (sharpTag V 1))
  ml : V.Rel G.C V.omega G.ML (sharpRootRead V (sharpTag V 2))
  mr : V.Rel G.C V.omega G.MR (sharpRootRead V (sharpTag V 3))
  mark : V.Rel G.C V.omega G.Mk (sharpRootRead V (sharpTag V 4))
  fl : V.Rel G.C G.C G.Fl (sharpChildRead V (sharpTag V 5))
  fr : V.Rel G.C G.C G.Fr (sharpChildRead V (sharpTag V 6))
  bdy : V.Rel G.C G.C G.Bdy (sharpChildRead V (sharpTag V 7))

theorem sharp_root_syntax_of_literal {G : SharpTruthFrame V U Par} {P : V.obj}
    (h : sharpLiteralSyntax V P G.C G.EL G.ER G.ML G.MR G.Mk G.Fl G.Fr G.Bdy) :
    SharpFrameRootSyntax G := by
  obtain ⟨_,hc,el,er,ml,mr,mk,fl,fr,bdy⟩ := h
  refine ⟨?_,el,er,ml,mr,mk,fl,fr,bdy⟩
  intro e k i ec
  obtain ⟨e',k',i',_,_,iω,eq,_,_⟩ := (hc _).mp ec
  exact (ordered_inj (M := V) eq).2.symm ▸ iω

theorem sharp_marked_root_frame_match
    (N J : SharpTruthFrame V U Par) (ns : SharpFrameRootSyntax N) (js : SharpFrameRootSyntax J)
    {e k e' k' C b : V.obj}
    (nc : ∀ u, V.mem u C → V.mem (V.ordered (V.ordered e k) u) N.C)
    (jc : ∀ u, V.mem u C → V.mem (V.ordered (V.ordered e' k') u) J.C)
    (hb : V.mem b V.omega)
    (reads : ∀ t u v, V.mem t V.omega → V.mem u C → V.mem v V.omega →
      (sharpTagAt V e t u v ↔ sharpTagAt V e' t u v))
    (bounds : ∀ t u v, V.mem u C → sharpTagAt V e t u v → V.mem v b)
    (closed : ∀ t u v, V.mem u C → sharpTagAt V e' t u v →
      V.mem t (sharpChildrenTags V) → V.mem v C) :
    ∃ R, SharpFrameMatch V N J R b ∧
      ∀ u, V.mem u C → V.atPair R (V.ordered (V.ordered e k) u) (V.ordered (V.ordered e' k') u) := by
  let ncode (u : V.obj) := V.ordered (V.ordered e k) u
  let jcode (u : V.obj) := V.ordered (V.ordered e' k') u
  obtain ⟨R,rR⟩ := V.relate N.C J.C (push C (push (V.ordered e k) (V.env (V.ordered e' k'))))
    (fun s => ∃ u, V.mem u (s 2) ∧ s 0 = V.ordered (s 3) u ∧ s 1 = V.ordered (s 4) u)
    (by int16410)
  change V.Rel N.C J.C R (fun p q => ∃ u, V.mem u C ∧ p = ncode u ∧ q = jcode u) at rR
  have related (u : V.obj) (uc : V.mem u C) : V.atPair R (ncode u) (jcode u) :=
    (rR.2 _ _ (nc u uc) (jc u uc)).mpr ⟨u,uc,rfl,rfl⟩
  have split (p q : V.obj) (h : V.atPair R p q) :
      ∃ u, V.mem u C ∧ p = ncode u ∧ q = jcode u := by
    have e := sharp_rel_bound_cross rR h
    exact (rR.2 _ _ e.1 e.2).mp h
  have atom (t : Nat) (F F' : V.obj)
      (f : V.Rel N.C V.omega F (sharpRootRead V (sharpTag V t)))
      (f' : V.Rel J.C V.omega F' (sharpRootRead V (sharpTag V t)))
      (u : V.obj) (uc : V.mem u C) (v : V.obj) :
      V.atPair F (ncode u) v ↔ V.atPair F' (jcode u) v := by
    have one (hv : V.mem v V.omega) :
        V.atPair F (ncode u) v ↔ V.atPair F' (jcode u) v :=
      ((f.2 _ _ (nc u uc) hv).trans (sharp_literal_root_read V _ _ _ _ _)).trans
        ((reads _ _ _ (sharp_tag_natural V t) uc hv).trans
          ((sharp_literal_root_read V _ _ _ _ _).symm.trans (f'.2 _ _ (jc u uc) hv).symm))
    exact ⟨fun h => (one (sharp_rel_bound_cross f h).2).mp h,
      fun h => (one (sharp_rel_bound_cross f' h).2).mpr h⟩
  have child (t : Nat) (F F' : V.obj)
      (f : V.Rel N.C N.C F (sharpChildRead V (sharpTag V t)))
      (f' : V.Rel J.C J.C F' (sharpChildRead V (sharpTag V t)))
      (tag : V.mem (sharpTag V t) (sharpChildrenTags V)) :
      sharpCodeChildMatch V R N.C J.C F F' := by
    constructor
    · intro x y z h ed
      obtain ⟨u,uc,rfl,rfl⟩ := split x y h
      have zd := (sharp_rel_bound_cross f ed).2
      obtain ⟨v,eq,rd⟩ := (sharp_literal_child_read V _ _ _ _ _).mp ((f.2 _ _ (nc _ uc) zd).mp ed)
      have vω := ns.index e k v (eq ▸ zd)
      have r' := (reads _ _ _ (sharp_tag_natural V t) uc vω).mp rd
      have vc := closed _ _ _ uc r' tag
      exact ⟨jcode v,jc _ vc,(f'.2 _ _ (jc _ uc) (jc _ vc)).mpr
        ((sharp_literal_child_read V _ _ _ _ _).mpr ⟨v,rfl,r'⟩),eq.symm ▸ related _ vc⟩
    · intro x y z h ed
      obtain ⟨u,uc,rfl,rfl⟩ := split x y h
      have zd := (sharp_rel_bound_cross f' ed).2
      obtain ⟨v,eq,rd⟩ := (sharp_literal_child_read V _ _ _ _ _).mp ((f'.2 _ _ (jc _ uc) zd).mp ed)
      have vω := js.index e' k' v (eq ▸ zd)
      have vc := closed _ _ _ uc rd tag
      exact ⟨ncode v,nc _ vc,(f.2 _ _ (nc _ uc) (nc _ vc)).mpr
        ((sharp_literal_child_read V _ _ _ _ _).mpr ⟨v,rfl,(reads _ _ _ (sharp_tag_natural V t) uc vω).mpr rd⟩),
        eq.symm ▸ related _ vc⟩
  refine ⟨R,⟨hb,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,related⟩
  · intro x y h i; obtain ⟨u,uc,rfl,rfl⟩ := split x y h; exact atom 0 _ _ ns.el js.el u uc i
  · intro x y h i; obtain ⟨u,uc,rfl,rfl⟩ := split x y h; exact atom 1 _ _ ns.er js.er u uc i
  · intro x y h i; obtain ⟨u,uc,rfl,rfl⟩ := split x y h; exact atom 2 _ _ ns.ml js.ml u uc i
  · intro x y h i; obtain ⟨u,uc,rfl,rfl⟩ := split x y h; exact atom 3 _ _ ns.mr js.mr u uc i
  · intro x y h i; obtain ⟨u,uc,rfl,rfl⟩ := split x y h; exact atom 4 _ _ ns.mark js.mark u uc i
  · intro x y h i atomRead
    obtain ⟨u,uc,rfl,rfl⟩ := split x y h
    have one (t : Nat) (F : V.obj) (f : V.Rel N.C V.omega F (sharpRootRead V (sharpTag V t)))
        (j : V.atPair F (ncode u) i) : V.mem i b :=
      bounds _ _ _ uc ((sharp_literal_root_read V _ _ _ _ _).mp
        ((f.2 _ _ (nc _ uc) (sharp_rel_bound_cross f j).2).mp j))
    rcases atomRead with h|h|h|h|h
    · exact one 0 _ ns.el h
    · exact one 1 _ ns.er h
    · exact one 2 _ ns.ml h
    · exact one 3 _ ns.mr h
    · exact one 4 _ ns.mark h
  · exact child 5 _ _ ns.fl js.fl (sharp_child_tags V).1
  · exact child 6 _ _ ns.fr js.fr (sharp_child_tags V).2.1
  · exact child 7 _ _ ns.bdy js.bdy (sharp_child_tags V).2.2

end IU13B2.Dyadic.InternalTree.Loom
