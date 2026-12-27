import IU862Represented

open IU16410 IU823FO IU882 Classical
noncomputable section
namespace IU862.Native.Bridge
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

variable {Γ : Type u} {A : Ctx M Γ} {f g : Γ → M.obj}

theorem vValues (u : V A f) (v : V A g) :
    V A (fun a => Values M (f a) (g a)) := by
  let P := fun a z => GraphOn M M.omega z (fun x => read M (f a) (read M (g a) x))
  apply V.spec (r := P)
  · unfold P GraphOn
    apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.ex
    exact ((V.last _).mem (V.const M.omega)).and
      ((V.last A.up).up.eq ((V.last _).ord (u.up.up.up.rd (v.up.up.up.rd (V.last _)))))
  · intro a z
    have h : P a (Values M (f a) (g a)) :=
      internal_graph_spec ((V.const (f a)).rd ((V.const (g a)).rd (V.root M)))
    exact ⟨fun hz => graphOn_eq hz h (fun _ _ => rfl),fun e => e.symm ▸ h⟩

theorem vCountableSum (u : V A f) :
    V A (fun a => CountableCutSum M (f a)) := by
  apply V.spec (r := fun a z => ∀ y, M.mem y z ↔ ∃ n : N M, M.mem y (SumTo M (f a) n))
  · apply D.all
    apply D.iff ((V.last _).mem (V.last A).up)
    apply D.exN
    exact (V.last A.up).up.mem (vSumTo u.up.up.up (Num.norm (V.last _)))
  · intro a z
    have h (y : M.obj) :
        M.mem y (CountableCutSum M (f a)) ↔ ∃ n : N M, M.mem y (SumTo M (f a) n) := by
      simp only [CountableCutSum,unionValues_spec,sumBank_read]
    exact ⟨fun e => M.ext _ _ fun y => (e y).trans (h y).symm,fun e => e.symm ▸ h⟩

theorem dDisjoint (v : V A g) : D A (fun a => DisjointRoster M (g a)) := by
  unfold DisjointRoster
  apply D.allN
  apply D.allN
  have i := (Num.norm (V.last A)).up
  have j := Num.norm (V.last A.up)
  apply D.imp (i.lt j)
  apply D.all
  exact (((V.last _).mem (v.up.up.rd i.v).up).and
    ((V.last _).mem (v.up.up.rd j.v).up)).neg

theorem dProbability (u : V A f) : D A (fun a => BorelProbability M (f a)) := by
  unfold BorelProbability
  apply D.and (dMaps u)
  apply D.and ((u.rd (V.const _)).eq (V.const _))
  apply D.and ((u.rd (V.const _)).eq (V.const _))
  apply D.all
  apply D.imp (dMaps (V.last _))
  apply D.imp (dDisjoint (V.last _))
  exact (u.up.rd (vRosterUnion (V.last _))).eq (vCountableSum (vValues u.up (V.last _)))

theorem dRowLaw (u : V A f) (v : V A g) :
    D A (fun a => RowRepresentsDegreeLaw M (f a) (g a)) := by
  unfold RowRepresentsDegreeLaw
  apply D.all
  apply D.imp (dSub (V.last _) (V.const _))
  apply D.iff ((V.last _).mem v.up)
  apply D.ex
  apply D.and ((V.last _).mem (V.const _))
  apply D.and ((u.up.up.rd (V.last _)).eq (V.const _))
  apply D.allR
  have x := RV.view (V.last A.up.up)
  exact (x.v.mem (V.last A.up).up).imp ((V.degree x).mem (V.last A).up.up)

end IU862.Native.Bridge
end
