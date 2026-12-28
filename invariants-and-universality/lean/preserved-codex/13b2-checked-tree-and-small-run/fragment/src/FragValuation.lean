import FragHistory
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

namespace Read
open BinaryNames

variable {R : V.obj}

theorem History.total (h : History V T F R g) (t : V.isTrans T) (m : V.mem x T) :
    ∃ y, V.atPair g x y := by
  obtain ⟨B,d⟩ := V.cut T (V.env g) (fun s => ¬ ∃ y, V.atPair (s 1) (s 0) y) (by int16410)
  change ∀ i, V.mem i B ↔ V.mem i T ∧ ¬ ∃ y, V.atPair g i y at d
  by_contra ne
  obtain ⟨i,hi,min⟩ := raw_name_minimal t (B := B) (fun _ u => ((d _).mp u).1)
    ⟨_,(d x).mpr ⟨m,ne⟩⟩
  obtain ⟨a,n⟩ := (d i).mp hi
  have lower (j) (r : Live V F i j) : ∃ v, V.atPair g j v :=
    Classical.byContradiction fun b => min j ((d j).mpr ⟨stays t a r,b⟩) (falls r)
  obtain ⟨y,q⟩ := V.cut R (push F (push i (V.env g)))
    (fun s => ∃ j, Live V (s 1) (s 2) j ∧ V.atPair (s 3) j (s 0)) (by unfold Live; int16410)
  change ∀ v, V.mem v y ↔ V.mem v R ∧ ∃ j, Live V F i j ∧ V.atPair g j v at q
  have eq (v) : V.mem v y ↔ ∃ j, Live V F i j ∧ V.atPair g j v := by
    rw [q]
    refine ⟨And.right,fun e => ⟨?_,e⟩⟩
    obtain ⟨j,_,w⟩ := e
    exact (h.outputs _).mpr ⟨_,h.edge.mp w⟩
  let G := V.adjoin g (V.ordered i y)
  have edge (j z) (ok : ∃ v, V.atPair g j v) : V.atPair G j z ↔ V.atPair g j z := by
    unfold G
    rw [add_edge]
    exact ⟨fun e => e.elim id (fun b => (n (b.1 ▸ ok)).elim),Or.inl⟩
  apply n
  refine ⟨y,h.edge.mpr ⟨a,G,?_,(add_edge _ _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩⟩
  intro u v b e
  have base : (∀ j, Live V F u j → ∃ w, V.atPair g j w) ∧
      ∀ w, V.mem w v ↔ ∃ j, Live V F u j ∧ V.atPair g j w := by
    rcases (add_edge _ _ _ _ _ _).mp e with w|⟨rfl,rfl⟩
    · exact h.run t u v b w
    exact ⟨lower,eq⟩
  constructor
  · intro j l
    obtain ⟨w,p⟩ := base.1 _ l
    exact ⟨_,(edge j w ⟨_,p⟩).mpr p⟩
  intro w
  exact (base.2 _).trans (exists_congr fun j => and_congr_right fun l =>
    (edge _ _ (base.1 j l)).symm)

structure Evaluation (V : ZFCModel.{0}) (T F R g : V.obj) : Prop where
  trans : V.isTrans T
  map : V.Map g T R
  rule : ∀ x, V.mem x T → ∀ v, V.mem v (V.app g x) ↔
    ∃ y, Live V F x y ∧ V.app g y = v

theorem evaluate (t : V.isTrans T) (F : V.obj) : ∃ R g, Evaluation V T F R g := by
  obtain ⟨R,g,h⟩ := history t F
  have r : V.Rel T R g (Gives V T F) := by
    refine ⟨?_,fun _ _ a _ => h.edge.trans (and_iff_right a)⟩
    intro z b
    obtain ⟨i,j,a,e,rfl⟩ := (h.nodes _).mp b
    exact ⟨_,_,a,(h.outputs _).mpr ⟨_,a,e⟩,rfl⟩
  obtain ⟨b,_⟩ := r.map (by
    intro x m
    obtain ⟨y,q⟩ := h.total t m
    have a := h.edge.mp q
    exact ⟨y,(h.outputs _).mpr ⟨_,a⟩,a.2,fun _ _ e => same t m e a.2⟩)
  refine ⟨_,_,t,b,?_⟩
  intro x m v
  refine ((h.run t x _ m (b.2 _ m).2).2 v).trans (exists_congr fun j =>
    and_congr_right fun e => ?_)
  exact ⟨map_at b,fun l => l ▸ (b.2 _ (stays t m e)).2⟩

theorem Evaluation.val (e : Evaluation V T F R g) (a : V.mem x T) : V.Val F x (V.app g x) := by
  refine ⟨T,g,R,e.trans,a,e.map,rfl,?_⟩
  intro y m v
  rw [e.rule _ m]
  constructor
  · rintro ⟨i,⟨p,b,l⟩,k⟩
    exact ⟨i,p,stays e.trans m ⟨p,b,l⟩,b,l,k⟩
  exact fun ⟨i,p,_,b,l,k⟩ => ⟨i,⟨p,b,l⟩,k⟩
end Read

end IU13B2.Dyadic.Fragment
