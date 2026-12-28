import IU13BSparseRealization
import IU13BSparseRules

namespace IU13B1.Sparse
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
open IU13B2.Dyadic IU13B2.Dyadic.Fragment IU13B2.Dyadic.InternalTree.Rise
open IU13B.ModelBT.Wadge.Projective IU13B.ModelBT.Wadge.Projective.Short
open IU13B.ModelBT.Wadge.Projective.Short.Certificate
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 3000000

open IU16410.ZFCModel.Bank13B2
variable {N : ZFCModel.{0}} {ι : Inclusion M N} {G : Set M.obj} {I : N.obj}

theorem row_map (ι : Inclusion M N) :
    BinaryNames.Row N (ι.j R) (ι.j p) (ι.j x) (ι.j y) ↔ BinaryNames.Row M R p x y := by
  unfold BinaryNames.Row
  rw [←ι.ordered,ι.graph]

theorem link (w : Visible ι I G) (m : p ∈ G) (l : BinaryNames.Row M R p x y) :
    Linked N I (ι.j R) (ι.j x) (ι.j y) :=
  ⟨ι.j p,(w _).mpr ⟨p,m,rfl⟩,.inl ((row_map ι).mpr l)⟩

theorem link_origin (w : Visible ι I G) {i j : N.obj} (l : Linked N I (ι.j R) i j) :
    ∃ p ∈ G, ∃ x y, (BinaryNames.Row M R p x y ∨ BinaryNames.Row M R p y x) ∧
      ι.j x = i ∧ ι.j y = j := by
  obtain ⟨u,h,k⟩ := l
  obtain ⟨p,m,rfl⟩ := (w _).mp h
  obtain ⟨D,t,r⟩ := ground_transitive_cover M R
  have s : N.mem i (ι.j D) ∧ N.mem j (ι.j D) :=
    k.elim (fun a => (row_inside (trans_image ι t) ((ι.mem _ _).mpr r) a).2)
      (fun a => (row_inside (trans_image ι t) ((ι.mem _ _).mpr r) a).2.symm)
  obtain ⟨x,_,rfl⟩ := (ι.members _ _).mp s.1
  obtain ⟨y,_,rfl⟩ := (ι.members _ _).mp s.2
  exact ⟨p,m,x,y,k.imp (row_map ι).mp (row_map ι).mp,rfl,rfl⟩

theorem answer (h : Local M C E D G) (w : Visible ι I G)
    (m : p ∈ G) (l : Echo M E D R p a b) : Forward N I (ι.j R) (ι.j a) (ι.j b) := by
  intro z v
  obtain ⟨x,⟨t,i,k⟩,rfl⟩ := (live_image w _ _).mp v
  obtain ⟨q,j,e,f⟩ := h.dir _ m _ i
  obtain ⟨r,u,y,c,s⟩ := h.hit j (l q x e ⟨t,f,k⟩)
  exact ⟨_,(live_image w _ _).mpr ⟨_,h.read u c,rfl⟩,link w u s⟩

theorem except (h : Local M C E D G) (w : Visible ι I G)
    (m : p ∈ G) (l : Except M E R a b p) : Break N I (ι.j R) (ι.j a) (ι.j b) := by
  obtain ⟨x,x₀,k⟩ := l
  refine ⟨ι.j x,(live_image w _ _).mpr ⟨_,h.read m x₀,rfl⟩,?_⟩
  intro z v
  obtain ⟨y,⟨r,i,t⟩,rfl⟩ := (live_image w _ _).mp v
  obtain ⟨q,j,e,f⟩ := h.dir _ m _ i
  exact link w j (k q y e ⟨r,f,t⟩)

end IU13B1.Sparse
