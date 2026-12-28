import IU13BCodeDescent

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


theorem support (p : Candidate.Founded M R) (l : M.mem i M.omega)
    (z : Candidate.Val M M.omega R i a) :
    ∃ H, M.isTrans H ∧ M.AtMost H M.omega ∧ M.mem a H := by
  obtain ⟨T,f,h,r,_⟩ := Candidate.table p
  obtain ⟨D,d,k⟩ := small_image r (M.refl_bound _)
    (fun _ hi _ _ _ _ m n => Candidate.unique p hi m n)
  refine ⟨T,?_,ZFCModel.trans (sub_bound (fun _ u => (k _).mpr ⟨u,(h _).mp u⟩)) d,
    (h _).mpr ⟨i,l,z⟩⟩
  intro x m y n
  obtain ⟨j,u,v⟩ := (h x).mp m
  obtain ⟨b,e,_,w⟩ := (v.children u).2 y n
  exact (h y).mpr ⟨b,e,w⟩

/-- Recover an actual old Borel set from any real code available at
the earlier stage. Only the larger stage is assumed to have a value. -/
theorem recover (e : Inclusion M E) {W' : E.obj}
    (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (s : Generated M (M.power M.omega) T B)
    (p : Pairing M h) (l : M.mem t M.omega)
    (k : Represents E E.omega (E.power E.omega) (e.j h) (e.j t) (e.j g) (e.j u) (e.j r) W') :
    ∃ U, M.mem U B ∧ ∀ x, real M x → (E.mem (e.j x) W' ↔ M.mem x U) := by
  obtain ⟨Q,i,a',⟨i₀,_,q,f⟩,val',w⟩ := k
  have nat (j) (n : M.mem j M.omega) : E.mem (e.j j) E.omega := by
    rw [←e.natural,e.mem]
    exact n
  rw [←e.natural] at i₀
  obtain ⟨j,m,rfl⟩ := (e.members _ _).mp i₀
  obtain ⟨R,d⟩ := Candidate.decode M h t r
  have match' : Match e R Q := fun _ _ y z =>
    (q _ _ (nat _ y) (nat _ z)).trans ((bit_image e p l y z).trans (d.2 _ _ y z).symm)
  have b := descend e f match'
  obtain ⟨a,v⟩ := Candidate.total b m
  obtain rfl := Candidate.unique f (nat _ m) val' (lift_value e match' v)
  obtain ⟨H,t',c,r'⟩ := support b m v
  obtain ⟨U,z⟩ := total M.omega (M.power M.omega) a
  refine ⟨U,borel top s t' c r' z,?_⟩
  intro x hx
  exact absolute e hx (real_image e hx) z (by rw [e.natural]; exact w)

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
