import IU13BCodeImage

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


def Evaluates (M : ZFCModel.{0}) (o X h t g u r x : M.obj) :=
  ∃ U, Represents M o X h t g u r U ∧ M.mem x U

theorem eval_iff (m : Point M M.omega h g u r)
    (z : Represents M M.omega X h t g u r U) :
    Evaluates M M.omega X h t g u r x ↔ M.mem x U := by
  constructor
  · rintro ⟨V,v,k⟩
    exact function m v z ▸ k
  exact fun p => ⟨_,z,p⟩

theorem upward (e : Inclusion M E) (p : Pairing M h) (z : Candidate.Tags M t s g u v)
    (w : Represents M M.omega (M.power M.omega) h t g u r U) :
    ∃ W, Represents E E.omega (E.power E.omega) (e.j h) (e.j t) (e.j g) (e.j u) (e.j r) W ∧
      ∀ x, real M x → (E.mem (e.j x) W ↔ M.mem x U) := by
  obtain ⟨R,i,a,⟨n,k,d,c⟩,l,q⟩ := w
  obtain ⟨Q,f⟩ := Candidate.decode E (e.j h) (e.j t) (e.j r)
  have nat (x) (y : M.mem x M.omega) := (digits e (e.j x)).mpr ⟨x,y,rfl⟩
  have m : Match e R Q := fun _ _ y z' =>
    (f.2 _ _ (nat _ y) (nat _ z')).trans ((bit_image e p z.rel y z').trans (d _ _ y z').symm)
  obtain ⟨W,j⟩ := total E.omega (E.power E.omega) (e.j a)
  exact ⟨W,⟨Q,e.j i,e.j a,⟨nat _ n,(bit_image e p z.arg z.fst n).mpr k,f.2,rise e c m⟩,
    lift_value e m l,j⟩,fun x hx => absolute e hx (real_image e hx) q (by rw [e.natural]; exact j)⟩

theorem evaluate_image (e : Inclusion M E) (p : Pairing M h) (z : Candidate.Tags M t s g u v)
    (k : Point M M.omega h g u r)
    (w : Represents M M.omega (M.power M.omega) h t g u r U) (a : real M x) :
    Evaluates E E.omega (E.power E.omega) (e.j h) (e.j t) (e.j g) (e.j u) (e.j r) (e.j x) ↔
      M.mem x U := by
  obtain ⟨W,d,l⟩ := upward e p z w
  exact (eval_iff (point_image e p z.arg z.fst k) d).trans (l _ a)

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
