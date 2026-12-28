import LoomSequence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

theorem local_tape (r : FirstTrace.Roster V U X P) (g : FilterOver V U P F)
    (m : V.mem x X) : ∃ y, V.mem y X ∧ V.atPair (V.sUnion F) x y := by
  obtain ⟨D,d,z,b⟩ := r.hit_requirement m
  obtain ⟨p,i,t⟩ := g.meets D d b
  obtain ⟨y,j⟩ := ((z _).mp t).2
  obtain ⟨_,_,_,v,h⟩ := ((r.entries _).mp (g.sub _ i)).2.1 _ j
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) h
  exact ⟨_,v,(V.laws.union_spec _ _).mpr ⟨_,i,j⟩⟩

theorem local_single (r : FirstTrace.Roster V U X P) (g : FilterOver V U P F)
    (w : Portion V U W.Q Q) (e : Edges V X Q (V.sUnion F) L)
    (b : Maximal V Q L B) : Single V B := by
  rintro s _ _ u v ⟨J,rfl⟩ ⟨K,rfl⟩
  obtain ⟨x,y⟩ := (w _).mp (b.1 _ u)
  obtain ⟨z,t⟩ := (w _).mp (b.1 _ v)
  have l := (stock_pair W _ _).mp y
  have m := (stock_pair W _ _).mp t
  have d := components r.model.transitive x
  let Y := V.sUnion (V.pair J K)
  have h : V.mem (V.ordered s Y) Q :=
    (w _).mpr ⟨r.model.ordered d.1 (r.model.merge d.2 (components r.model.transitive z).2),
      (stock_pair W _ _).mpr ⟨l.1,merge_family W.handsets l.2.1 m.2.1,l.2.2⟩⟩
  have side {I} (o : V.mem (V.ordered s I) Q) (p : V.sub I Y) :
      V.atPair L (V.ordered s Y) (V.ordered s I) := by
    refine (e.2 _ _ h o).mpr ((edge_pair _ _ _ _ _ _ _ _).mpr ⟨refl s,p,?_⟩)
    intro a i
    obtain ⟨_,a₀,k⟩ := local_tape r g ((hands_inside r w o).1 _ i)
    exact ⟨_,a₀,k,fun _ _ no v d t => (no ⟨v,d,t⟩).elim⟩
  exact b.2.1 _ _ u v ⟨_,h,side (b.1 _ u) (fun _ a => (union_iff _ _ _ _).mpr (.inl a)),
    side (b.1 _ v) (fun _ a => (union_iff _ _ _ _).mpr (.inr a))⟩

theorem pin_exact (r : FirstTrace.Roster V U X P) (g : FilterOver V U P F)
    (w : Portion V U W.Q Q) (v : ValidStems W S) (j : Single V B)
    (h : ReadsTable V Q N F B) (m : V.mem a F) (d : ∀ s, V.mem s S → Pin V P Q N s a) :
    (∀ q, V.mem q B ↔ V.mem q Q ∧ Support V P N a q) ∧ Fixed V a B := by
  have right (q) (b : V.mem q Q) (t : Support V P N a q) : V.mem q B := by
    obtain ⟨x,y,l,e⟩ := t
    exact (h _).mpr ⟨b,x,g.weaker _ _ m y e,l⟩
  have left (s J) (u : V.mem (V.ordered s J) B) :
      Support V P N a (V.ordered s J) ∧ ∀ x, V.mem x J → Has V a x := by
    obtain ⟨q,t,l,e⟩ := (h _).mp u
    have y := (stock_pair W _ _).mp ((w _).mp q).2
    obtain ⟨_,b,i,k⟩ := g.directed _ _ m l
    obtain ⟨K,_,q',rfl,x,o⟩ := (d _ ((v _).mpr ⟨y.1,y.2.2⟩)).resolve_right
      (fun no => (no _ q ⟨_,rfl⟩ _ (g.sub _ l) e).blocks (r.ok (g.sub _ b)) i k)
    obtain rfl := (ordered_inj (M := V) (j _ _ _ u (right _ q' x) ⟨_,rfl⟩ ⟨_,rfl⟩)).2
    exact ⟨x,o⟩
  refine ⟨fun q => ⟨fun u => ⟨((h _).mp u).1,?_⟩,fun e => right _ e.1 e.2⟩,?_⟩
  · obtain ⟨s,J,_,rfl⟩ := split_stock W ((w _).mp ((h _).mp u).1).2
    exact (left _ _ u).1
  rintro s J _ u rfl
  exact (left _ _ u).2

end IU13B2.Dyadic.InternalTree.Loom
