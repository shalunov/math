import LoomInside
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

theorem local_check (g : FilterOver V U P F) (e : Read.Evaluation V U F R v)
    (m : V.mem T U) (k : Labels V P T) (h : V.atPair T x u) : V.app v u = x := by
  obtain ⟨B,b⟩ := V.cut U (push T (V.env v))
    (fun s => ∃ w, V.atPair (s 1) (s 0) w ∧ ¬ V.atPair (s 2) w (s 0)) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i U ∧ ∃ w, V.atPair T i w ∧ ¬ V.atPair v w i at b
  have inside {a w} (d : V.atPair T a w) := components e.trans (e.trans _ m _ d)
  have fail {a w} (d : V.atPair T a w) (n : V.app v w ≠ a) :=
    (b _).mpr ⟨(inside d).1,w,d,fun t => n (map_at e.map t)⟩
  by_contra no
  obtain ⟨a,z,t⟩ := V.laws.foundation B (fun eq => V.laws.empty_spec x (eq ▸ fail h no))
  obtain ⟨_,w,d,l⟩ := (b _).mp z
  have ih {i j} (a' : V.mem i a) (p : V.atPair T i j) : V.app v j = i :=
    Classical.byContradiction fun n => t _ a' (fail p n)
  have hw := (inside d).2
  have eq : V.app v w = a := by
    apply V.laws.ext
    intro y
    rw [e.rule _ hw]
    constructor
    · rintro ⟨_,⟨_,_,j⟩,rfl⟩
      obtain ⟨_,b,c⟩ := (k _ _ d).2 _ _ j
      exact (ih b c).symm ▸ b
    intro y₀
    obtain ⟨_,j,f⟩ := (k _ _ d).1 _ y₀
    obtain ⟨_,i⟩ := g.nonempty
    exact ⟨_,⟨_,i,f _ (g.sub _ i)⟩,ih y₀ j⟩
  exact l (eq ▸ (e.map.2 _ hw).2)

def EdgeCut (V : ZFCModel.{0}) (U : V.obj) :=
  ∀ A X P T, V.mem A U → V.mem X U → V.mem P U → V.mem T U →
    ∃ N, V.mem N U ∧ ∀ u p, V.atPair N u p ↔ V.mem p P ∧
      ∃ z, V.mem z A ∧ V.atPair T z u ∧ Edge V V.omega X p z

theorem regular_edge (h : Universe V k d H) : EdgeCut V H := by
  intro A X P T _ _ p t
  obtain ⟨K,w⟩ := V.cartesian (V.sUnion (V.sUnion T)) P
  have i := small_product h (InternalTree.small_union h (InternalTree.small_union h t)) p w
  obtain ⟨N,n⟩ := V.cut K (push A (push T (push V.omega (V.env X))))
    (fun s => ∃ u p z, s 0 = V.ordered u p ∧ V.mem z (s 1) ∧ V.atPair (s 2) z u ∧
      Edge V (s 3) (s 4) p z)
    (by repeat first | apply dEdge | apply ZFCModel.D.some | apply ZFCModel.D.both |
          apply ZFCModel.D.orderedEq | apply ZFCModel.D.atom | apply ZFCModel.D.atPair)
  refine ⟨N,h.subset i (fun _ l => ((n _).mp l).1),?_⟩
  intro u p
  constructor
  · intro l
    obtain ⟨j,_,_,z,b,y,q,r⟩ := (n _).mp l
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) b
    exact ⟨((product_entry w _ _).mp j).2,z,y,q,r⟩
  rintro ⟨l,z,b,y,q⟩
  exact (n _).mpr ⟨(product_entry w _ _).mpr ⟨second_bound y,l⟩,_,_,_,rfl,b,y,q⟩

end IU13B2.Dyadic.InternalTree.Loom
