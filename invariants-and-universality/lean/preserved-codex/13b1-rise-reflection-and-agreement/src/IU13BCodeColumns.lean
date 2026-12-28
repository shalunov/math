import IU13BCodeRecover

namespace IU13B.ModelBT.Wadge.Projective.SyntaxTree
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU16410.ZFCModel.Bank13B2
open Line.Lz
variable {M E : ZFCModel.{0}} {o X U V A B D H R T Y W P J S Z F K L : M.obj}
  {a b c d e f g h i j k l m n r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


def Columns (M : ZFCModel.{0}) (h A F : M.obj) :=
  M.Map F (M.power M.omega) (M.power M.omega) ∧
  ∀ x, real M x → ∃ U, SectionAt M (M.power M.omega) A x U ∧
    Represents M M.omega (M.power M.omega) h M.empty (M.succ M.one) M.empty (M.app F x) U

theorem columns (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (s : Generated M (M.power M.omega) T B)
    (p : Pairing M h) (sec : Sections M (M.power M.omega) B A) : ∃ F, Columns M h A F := by
  obtain ⟨R,d⟩ := M.relate (M.power M.omega) (M.power M.omega)
    (push (M.power M.omega) (push A (push M.omega (push h (push M.empty (M.env (M.succ M.one)))))))
    (fun z => ∃ U, SectionAt M (z 2) (z 3) (z 0) U ∧
      Represents M (z 4) (z 2) (z 5) (z 6) (z 7) (z 6) (z 1) U)
    (by apply ZFCModel.D.some; apply ZFCModel.D.both; · unfold SectionAt; int16410
        apply dRepresents)
  change M.Rel _ _ R (fun x r => ∃ U, SectionAt M (M.power M.omega) A x U ∧
    Represents M M.omega (M.power M.omega) h M.empty (M.succ M.one) M.empty r U) at d
  obtain ⟨F,m,k⟩ := select d (fun x hx => by
    obtain ⟨U,b,u⟩ := sec x hx
    obtain ⟨r,i,j⟩ := encode p (Candidate.tags M) ((characterization top s _).mp b)
    exact ⟨r,i,U,u,j⟩)
  exact ⟨F,m,k⟩

theorem restriction (e : Inclusion M E) {A' F' : E.obj}
    (top : ∀ V, M.mem V T ↔ CantorOpen M V)
    (s : Generated M (M.power M.omega) T B)
    (p : Pairing M h) (c : Columns E (e.j h) A' F')
    (a : M.Rel (M.power M.omega) (M.power M.omega) A (fun x y => E.atPair A' (e.j x) (e.j y)))
    (l : ∀ x, real M x → e.j (M.app F x) = E.app F' (e.j x)) :
    Sections M (M.power M.omega) B A := by
  intro x hx
  obtain ⟨U,v,w⟩ := c.2 _ (real_image e hx)
  rw [←l _ hx] at w
  obtain ⟨V,b,k⟩ := recover e (g := M.succ M.one) (u := M.empty) (r := M.app F x)
    (W' := U) top s p M.laws.infinity.1.1 (by
      change Represents E E.omega _ _ _ (e.j (M.succ (M.succ M.empty))) _ _ _
      rw [e.succ,e.succ,e.zero]
      exact w)
  refine ⟨V,b,fun y => ?_⟩
  by_cases j : real M y
  · exact (k _ j).symm.trans ((v _).trans ((and_iff_right (real_image e j)).trans
      ((a.2 _ _ hx j).symm.trans (and_iff_right j).symm)))
  exact iff_of_false (fun m => j (s.sigma.sets _ b _ m)) (fun m => j m.1)

end IU13B.ModelBT.Wadge.Projective.SyntaxTree
