import IU641Single
open IU16410 IU823FO
noncomputable section
namespace IU641.FO
universe u
open Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}

open InvariantsUniversality.Chapter6
namespace TailLift
variable {s : Fn M} {R I x y B : M.obj}


/-- Every internal full subset contains the quotient range of a continuous
reduction on the whole grid. The reduction is obtained by the game on a
dense Gδ, with singleton dependencies and a fixed internal real code. -/
theorem continuous_copy (ad : AD M) (h : Full M (X1 M) B) :
    ∃ F, Reduction1 M F ∧ ∀ x, M.mem x (grid M) → M.mem (cls1 M (read M F x)) B := by
  obtain ⟨sub,I,b⟩ := h
  obtain ⟨s,v⟩ := win ad sub b
  obtain ⟨H,hH⟩ := v.1
  rw [← hH.fun_eq] at v
  obtain ⟨R,e⟩ := graph_exists (t:=fun n => lo (val M H n)) (by fd)
  obtain ⟨r,_,d,g⟩ := reply_code M R
  obtain ⟨P,L,a⟩ := single M r
  let c (x) := pack M (read M L x)
  have ready (x) (hx : M.mem x (grid M)) : Ready R (c x) := g _ (a.pass d hx)
  obtain ⟨F,f,t⟩ := make_graph (X:=grid M)
    (liftedV H R (packV ((V.const L).rd (V.root M)))) (fun _ _ => unpack_grid M _)
  have eq (x) (hx : M.mem x (grid M)) :
      cls1 M (read M F x) = read M I (cls1 M (read M L x)) := by
    rw [t _ hx]
    have u := play v e.val_eq (ready x hx) (pack_real _ _)
    unfold c at u
    rw [unpack_pack (a.g.2 _ hx)] at u
    exact u
  have q (x) (hx : M.mem x (grid M)) := (X1_spec M _).mpr ⟨_,a.g.2 x hx,rfl⟩
  refine ⟨F,⟨f,?_,?_⟩,?_⟩
  · intro x hx n
    obtain ⟨m,w⟩ := lifted_cont H (ready x hx) n
    refine ⟨m,?_⟩
    intro y hy u
    rw [t _ hx,t _ hy]
    exact w _ (a.close hx hy u)
  · intro x y hx hy
    have u : read M I (cls1 M (read M L x)) = read M I (cls1 M (read M L y)) ↔
        cls1 M (read M L x) = cls1 M (read M L y) :=
      ⟨bij_inj b (q _ hx) (q _ hy),congrArg (read M I)⟩
    rw [← cls1_eq (f.2 _ hy),eq _ hx,eq _ hy,u,cls1_eq (a.g.2 _ hy),a.reduce hx hy]
  · intro x hx
    rw [eq _ hx]
    exact (bij_val b (q _ hx)).1

end TailLift
end IU641.FO
