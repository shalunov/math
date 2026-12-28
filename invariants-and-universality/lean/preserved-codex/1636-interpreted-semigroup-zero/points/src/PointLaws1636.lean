import PointObjects1636

/-! Transfer associativity and the size bound on each Boolean piece,
with embeddings into the original ordinal, then into the real objects. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] {U : Ultra A}
    {p : A} {M : Hosts.Semi A} {X Y G : Obj U}

theorem sub_injection (s : Sub X Y) : ∃ J, Inj J X Y := by
  obtain ⟨J,b,e⟩ := Local.relation (Q := fun _ x y => x = y)
    (A := A) (fun x y => (SectionName.raw x).equal (.raw y)) U X Y
  refine ⟨J,⟨b,fun x hx => ?_⟩,fun _ _ _ _ _ a c =>
    ((e ..).mp a).2.2.trans ((e ..).mp c).2.2.symm⟩
  exact ⟨_,⟨s x hx,(e ..).mpr ⟨hx,s x hx,rfl⟩⟩,fun _ h => ((e ..).mp h.2).2.2.symm⟩

theorem semigroup_assoc (f : Binary X G) (a : SemigroupReduct X G G)
    {x y z u v w t : Obj U} (h : App G x y u) (j : App G y z v)
    (k : App G u z w) (r : App G x v t) : w = t := by
  obtain ⟨hx,hy⟩ := (pair_iff U ..).mp (Arr.bounds f h).1
  have hz := ((pair_iff U ..).mp (Arr.bounds f j).1).2
  have left : Eval3 G G (null U) x y z (.mul (.mul .x .y) .z) w := by
    simp only [Eval3]
    exact ⟨u,z,⟨x,y,rfl,rfl,h⟩,rfl,k⟩
  have right : Eval3 G G (null U) x y z (.mul .x (.mul .y .z)) t := by
    simp only [Eval3]
    exact ⟨x,v,rfl,⟨y,z,rfl,rfl,j⟩,r⟩
  exact Eval3.unique f f _ ((a.2 x hx y hy z hz w).mp left) right

theorem PointModel.reduct (m : PointModel M U X G) (l : M.Laws p) (h : U.holds p) :
    SemigroupReduct X G G := by
  obtain ⟨rfl,g,k⟩ := m
  refine ⟨rfl,fun a ha b hb c hc w => ?_⟩
  obtain ⟨x,rfl,hx⟩ := point_rep l h ha
  obtain ⟨y,rfl,hy⟩ := point_rep l h hb
  obtain ⟨z,rfl,hz⟩ := point_rep l h hc
  have eq : pt U (M.mul (M.mul x y) z) = pt U (M.mul x (M.mul y z)) := by
    apply (pt_eq ..).mpr
    exact U.up (l.assoc _ inf_le_left x y z (inf_le_right.trans inf_le_left)
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (inf_le_right.trans (inf_le_right.trans inf_le_right))) (U.meet h (U.meet hx (U.meet hy hz)))
  have left : Eval3 G G (null U) (pt U x) (pt U y) (pt U z) (.mul (.mul .x .y) .z)
      (pt U (M.mul (M.mul x y) z)) := by
    simp only [Eval3]
    exact ⟨_,_,⟨_,_,rfl,rfl,k x y hx hy⟩,rfl,k _ z (has_mul l h hx hy) hz⟩
  have right : Eval3 G G (null U) (pt U x) (pt U y) (pt U z) (.mul .x (.mul .y .z))
      (pt U (M.mul x (M.mul y z))) := by
    simp only [Eval3]
    exact ⟨_,_,rfl,⟨_,_,rfl,rfl,k y z hy hz⟩,k x _ hx (has_mul l h hy hz)⟩
  rw [eq] at left
  exact ⟨fun t => (Eval3.unique g g _ t left).symm ▸ right,
    fun t => (Eval3.unique g g _ t right).symm ▸ left⟩

theorem PointModel.small (m : PointModel M U X G) (l : M.Laws p) (h : U.holds p)
    (a : Arithmetic U) : SmallReduct SemigroupReduct X G G := by
  refine ⟨m.law,m.law,m.reduct l h,(small_iff a X).mpr ?_⟩
  rw [m.shape]
  exact sub_injection (point_sub U M)
end IU.Model1636.Extension
