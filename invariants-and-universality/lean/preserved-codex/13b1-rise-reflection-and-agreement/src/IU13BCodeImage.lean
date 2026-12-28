import IU13BCodePointed

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


variable (e : Inclusion M E) {Q : E.obj}

theorem digits (x : E.obj) : E.mem x E.omega ↔ ∃ i, M.mem i M.omega ∧ e.j i = x := by
  rw [←e.natural,e.members]

/-- A ground table of membership values suffices even for minimization
over a new, nonempty set of old indices in E. -/
theorem rise (f : Candidate.Founded M R) (l : Match e R Q) : Candidate.Founded E Q := by
  obtain ⟨T,F,h,_,d⟩ := Candidate.table f
  intro D s a
  obtain ⟨Y,y⟩ := E.cut (e.j T) (push D (E.env (e.j F)))
    (fun z => ∃ i, E.mem i (z 1) ∧ E.atPair (z 2) i (z 0)) (by int16410)
  change ∀ x, E.mem x Y ↔ E.mem x (e.j T) ∧ ∃ i, E.mem i D ∧ E.atPair (e.j F) i x at y
  have image {i b} (hi : M.mem i M.omega) (m : E.mem (e.j i) D)
      (p : Candidate.Val M M.omega R i b) : E.mem (e.j b) Y :=
    (y _).mpr ⟨(e.mem _ _).mpr ((h _).mpr ⟨i,hi,p⟩),_,m,(e.graph _ _ _).mpr ((d _ _).mpr ⟨hi,p⟩)⟩
  obtain ⟨i,m⟩ := a
  obtain ⟨k,v,rfl⟩ := (digits e _).mp (s i m)
  obtain ⟨b,p⟩ := Candidate.total f v
  obtain ⟨x,t,n⟩ := E.laws.foundation Y (nonempty_set (image v m p))
  obtain ⟨z,j,u,w⟩ := (y _).mp t
  obtain ⟨a,_,rfl⟩ := (e.members _ _).mp z
  obtain ⟨q,c,rfl⟩ := (digits e _).mp (s j u)
  have val := ((d _ _).mp ((e.graph _ _ _).mp w)).2
  refine ⟨_,u,?_⟩
  intro r h' edge
  obtain ⟨r',l',rfl⟩ := (digits e _).mp (s r h')
  obtain ⟨z,w,v⟩ := (val.children c).1 _ l' ((l _ _ l' c).mp edge)
  exact n _ ((e.mem _ _).mpr v) (image l' h' w)

theorem point_image (p : Pairing M h) (a : M.mem g M.omega) (b : M.mem u M.omega)
    (w : Point M M.omega h g u r) : Point E E.omega (e.j h) (e.j g) (e.j u) (e.j r) := by
  intro i j hi hj m l
  obtain ⟨x,n,rfl⟩ := (digits e _).mp hi
  obtain ⟨y,k,rfl⟩ := (digits e _).mp hj
  exact congrArg e.j (w _ _ n k ((bit_image e p a b n).mp m) ((bit_image e p a b k).mp l))

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
