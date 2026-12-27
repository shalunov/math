import IU13BRankLine
import IU13BDyChoice
namespace IU13B.ModelBT.Wadge.Rank
open IU16410 IU16410.ZFCModel Line.Lz Line.Intervals Line.Dyad
universe u
variable {M : ZFCModel.{u}} {L : Line M}
  {I J F f g A D A' D' P Q r t B T C W d H Y N E : M.obj}

theorem pull_reduction (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (c : Cont M (M.power M.omega) T I r f)
    (s : SquareInverse M (M.power M.omega) f A D)
    (h : toSquare M P T W D) : pairReduction M T I r W A := by
  obtain ⟨u,v,p,q,w⟩ := (reduction_iff z ct).mp h
  obtain ⟨u',p',l⟩ := composition (show Cont M _ _ _ _ u from p) c
  obtain ⟨v',q',k⟩ := composition (show Cont M _ _ _ _ v from q) c
  refine ⟨u',v',p',q',fun x hx => ?_⟩
  rw [l _ hx,k _ hx]
  exact (w _ hx).trans (s _ _ (p.1.2 _ hx).1 (q.1.2 _ hx).1)

theorem complement_inverse (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (q : M.Product I I Q) (m : M.Map f (M.power M.omega) I)
    (s : SquareInverse M (M.power M.omega) f A D)
    (a : complement M Q A A') (b : complement M P D D') :
    SquareInverse M (M.power M.omega) f A' D' := by
  intro x y hx hy
  have p := (z _).mpr ⟨x,y,hx,hy,rfl⟩
  have k := (q _).mpr ⟨_,_,(m.2 _ hx).1,(m.2 _ hy).1,rfl⟩
  exact (b _).trans ((and_iff_right p).trans
    ((not_congr (s _ _ hx hy)).trans ((and_iff_right k).symm.trans (a _).symm)))

theorem dyadic_both (w : words M H) (m : M.Map d H M.omega) (inj : M.InjOn d H)
    (wf : WF M H d W) (ct : ∀ U, M.mem U T ↔ CantorOpen M U)
    (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (e : Expansion L I J F f) (top : ∀ U, M.mem U t ↔ L.Open U)
    (sp : Subspace M I t r) (b : Generated M I r B) (q : M.Product I I Q)
    (s : SquareInverse M (M.power M.omega) f A D) (cd : complement M P D D')
    (sec : Sections M I B A) (tests : Tests M I r B A) (agree : Agreement M I r) :
    ¬toSquare M P T W D ∧ ¬toSquare M P T W D' := by
  obtain ⟨A',ca⟩ := M.cut Q (M.env A) (fun t => ¬ M.mem (t 0) (t 1)) (by int16410)
  have c := Line.Dyad.continuous e top sp ct
  have s' := complement_inverse z q e.map s (show complement M Q A A' from ca) cd
  obtain ⟨u,v⟩ := interval_both w m inj wf ct e.setup.valid top e.segment sp b q ca sec tests agree
  exact ⟨fun h => u (pull_reduction z ct c s h),fun h => v (pull_reduction z ct c s' h)⟩

end IU13B.ModelBT.Wadge.Rank
