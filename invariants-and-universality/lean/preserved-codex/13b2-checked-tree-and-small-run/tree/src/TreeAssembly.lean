import TreeStage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r s t u v w n m l : V.obj}

theorem refines (a : Place V U T E x y) (m : V.mem x T) :
    (∀ i, V.mem i T → V.atPair E x i → ∃ j, Place V U T E i j) ∧
    ∀ j, V.mem j y ↔ ∃ i, V.mem i T ∧ V.atPair E x i ∧ Place V U T E i j := by
  obtain ⟨p,c,h,b⟩ := a
  obtain ⟨g,l⟩ := h x y m b
  constructor
  · intro i u v
    obtain ⟨j,r⟩ := g i u v
    exact ⟨_,_,c,h,r⟩
  intro j
  rw [l]
  constructor
  · exact fun ⟨i,u,v,e⟩ => ⟨i,u,v,p,c,h,e⟩
  rintro ⟨i,u,v,e⟩
  obtain ⟨z,w⟩ := g i u v
  exact ⟨i,u,v,unique u (y := z) ⟨p,c,h,w⟩ e ▸ w⟩

structure Assembly (V : ZFCModel.{0}) (U T E A R f : V.obj) : Prop where
  domain : Available V U T E A
  old : V.mem f U
  graph : V.Map f A R
  agrees : ∀ i, V.mem i A → Place V U T E i (V.app f i)

theorem assembly (h : Basis V U) (m : V.mem T U) (e : V.mem E U) :
    ∃ A R f, V.mem A U ∧ V.mem R U ∧ Assembly V U T E A R f := by
  obtain ⟨A,d,c⟩ := h.domain m e
  obtain ⟨R,f,b,k,g,q⟩ := h.replace d m e (by
    intro i u
    obtain ⟨a,y,w⟩ := (c _).mp u
    exact ⟨_,w,fun _ t => unique a t w⟩)
  exact ⟨_,_,_,d,b,c,k,g,q⟩

namespace Assembly
variable (d : Assembly V U T E A R f)
include d

theorem edge : V.atPair f x y ↔ V.mem x T ∧ Place V U T E x y := by
  constructor
  · intro a
    have n := (pair_domain d.graph a).1
    exact ⟨((d.domain _).mp n).1,map_at d.graph a ▸ d.agrees _ n⟩
  rintro ⟨m,n⟩
  have a := (d.domain _).mpr ⟨m,_,n⟩
  have b := (d.graph.2 _ a).2
  rw [unique m (d.agrees _ a) n] at b
  exact b

theorem segment : Segment V T E f := by
  intro x y m n
  obtain ⟨c,k⟩ := refines (d.edge.mp n).2 m
  constructor
  · intro i u e
    obtain ⟨j,g⟩ := c _ u e
    exact ⟨_,d.edge.mpr ⟨u,g⟩⟩
  intro j
  exact (k j).trans (exists_congr fun i => and_congr_right fun u =>
    and_congr_right fun _ => ⟨fun w => d.edge.mpr ⟨u,w⟩,fun w => (d.edge.mp w).2⟩)

theorem insert (h : Basis V U) (t : V.mem T U) (e : V.mem E U)
    (m : V.mem x T) (n : ¬ V.mem x A) (l : ∀ i, V.mem i T → V.atPair E x i → V.mem i A) :
    False := by
  obtain ⟨y,r,b⟩ := h.fiber t e d.old m
  let p := V.adjoin f (V.ordered x y)
  have inc (i j) (q : V.mem i A) : V.atPair p i j ↔ V.atPair f i j :=
    (Fragment.add_edge _ _ _ _ _ _).trans
      ⟨fun s => s.elim id (fun z => (n (z.1 ▸ q)).elim),Or.inl⟩
  apply n
  refine (d.domain x).mpr ⟨m,y,p,h.adjoin d.old (h.ordered (h.transitive _ t _ m) r),
    ?_,(Fragment.add_edge _ _ _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro i j u g
  have base : (∀ z, V.mem z T → V.atPair E i z → V.mem z A) ∧ Section V T E f i j := by
    rcases (Fragment.add_edge _ _ _ _ _ _).mp g with z|⟨rfl,rfl⟩
    · obtain ⟨a,w⟩ := d.segment _ _ u z
      refine ⟨?_,w⟩
      intro v a₁ a₂
      obtain ⟨_,k⟩ := a _ a₁ a₂
      exact (pair_domain d.graph k).1
    exact ⟨l,b⟩
  constructor
  · intro z c a
    have v := base.1 _ c a
    exact ⟨_,(inc _ _ v).mpr (d.graph.2 _ v).2⟩
  intro w
  exact (base.2 w).trans (exists_congr fun _ => and_congr_right fun c =>
    and_congr_right fun a => (inc _ _ (base.1 _ c a)).symm)
end Assembly

end IU13B2.Dyadic.InternalTree
