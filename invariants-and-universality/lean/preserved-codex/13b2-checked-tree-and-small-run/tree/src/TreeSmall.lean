import TreeMinimal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

open Fragment

theorem small_mem (h : Universe V k χ H) (m : V.mem x H) : V.AtMost x k := by
  obtain ⟨_,t,i,s⟩ := (h.member _).mp m
  exact ZFCModel.trans (sub_bound (t _ i)) s

theorem closed_small (h : Universe V k χ H) (s : V.sub X H) (size : V.AtMost X k) :
    V.mem X H := by
  let pred : GroundRelation V := fun e x y => V.isTrans y ∧ V.mem x y ∧ V.AtMost y (e 0)
  have cp : InternallyCodedRelation V pred := by
    intro ι i j
    unfold pred Sets.isTrans
    apply D.both
    · int16410
    exact (D.atom V i j).both (D.atMost V j (ι 0))
  obtain ⟨W,d⟩ := ground_internal_witness_bound (ground_transitive_cover V) cp (V.env k) X
  obtain ⟨b,e⟩ := V.relate X W (V.env k)
    (fun r => pred (fun i => r (i+2)) (r 0) (r 1)) (cp (fun i => i+5) 0 1)
  obtain ⟨f,m,w⟩ := select e (fun i hi => d i hi ((h.member i).mp (s i hi)))
  change ∀ i, V.mem i X → V.isTrans (V.app f i) ∧ V.mem i (V.app f i) ∧
    V.AtMost (V.app f i) k at w
  obtain ⟨U,t⟩ := V.cut (V.sUnion W) (push X (V.env f))
    (fun r => ∃ i j, V.mem i (r 1) ∧ V.atPair (r 2) i j ∧ V.mem (r 0) j) (by int16410)
  have eq (x) : V.mem x U ↔ ∃ i, V.mem i X ∧ V.mem x (V.app f i) := by
    rw [t]
    constructor
    · rintro ⟨_,i,j,a,b,e⟩
      exact ⟨i,a,(map_at m b).symm ▸ e⟩
    rintro ⟨i,a,b⟩
    exact ⟨(V.laws.union_spec _ _).mpr ⟨_,(m.2 i a).1,b⟩,i,_,a,(m.2 _ a).2,b⟩
  apply h.subset_member (T := U)
  · intro x a y b
    obtain ⟨i,c,g⟩ := (eq x).mp a
    exact (eq y).mpr ⟨_,c,(w i c).1 _ g _ b⟩
  · obtain ⟨R,r⟩ := V.relate X U (V.env f)
      (fun a => ∃ y, V.atPair (a 2) (a 0) y ∧ V.mem (a 1) y) (by int16410)
    apply cover_bound (r := R) h.infinite size
    · intro x a
      obtain ⟨i,c,g⟩ := (eq x).mp a
      exact ⟨_,c,(r.2 _ _ c a).mpr ⟨_,(m.2 _ c).2,g⟩⟩
    intro i c B p
    refine ZFCModel.trans (sub_bound ?_) (w i c).2.2
    intro x a
    obtain ⟨i₁,i₂⟩ := (p x).mp a
    obtain ⟨_,g,v⟩ := (r.2 _ _ c i₁).mp i₂
    exact (map_at m g).symm ▸ v
  exact fun i a => (eq _).mpr ⟨_,a,(w i a).2.1⟩

end IU13B2.Dyadic.InternalTree
