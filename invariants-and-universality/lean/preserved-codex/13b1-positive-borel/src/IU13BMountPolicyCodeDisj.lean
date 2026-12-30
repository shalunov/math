import IU13BMountPolicyCodeLanguage
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.NativeGstar IU13B1.NativeGstar.Rule5Mount
namespace Policies
variable {b : GStarAtoms M} {d₀ : Book M}
variable {J K O V I E G L N Y Z X R₀ χ Γ W₀ P₀ X₀ B₀ U₀ V₀ A₀ : M.obj}
variable {Payload Marks rankX Clock append raw ii typ start act pos after pre : M.obj}
variable {k i j u s m a' c h' p' z' x' t' : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 30000000

open IU13B1.RankClock IU13B1.RankClock.Rule5.Frame IU13B1.RankClock.Rule5.Frame.Uniform
namespace NodeCode
variable {Prod Raw Idx Window Free Nm Var Global q α β key : M.obj}

theorem zero_successor (qw : M.mem q M.omega) : M.mem M.empty (M.succ q) := by
  rcases M.omega_ord.2.2 _ _ M.laws.infinity.1.1 qw with h|h|h
  · exact h.symm ▸ at_top M q
  · exact below_top h
  exact (M.laws.empty_spec _ h).elim

variable (rows : Rule5.Frame.Uniform.Family M Prod Raw Idx Window Free Nm Var Global)
    (vars : Variables M Var Nm Global)
include rows vars

theorem all_lists (qw : M.mem q M.omega) :
    Uniformly M Raw Idx Window Free Nm (fun _ => Lists M M.empty q) (fun j => M.mem j (triple M q)) := by
  let pars := push M.omega (push M.empty (push Raw (push Idx (push Window (push Free (M.env Nm))))))
  have h : ∀ n, M.mem n M.omega → ∃ a b c, a = M.succ n ∧ b = M.succ a ∧ c = M.succ b ∧
      CodeLists M M.omega M.empty Raw Idx Window Free Nm n c := by
    refine M.induct pars _ definable_lists ?_ ?_
    · refine ⟨_,_,_,rfl,rfl,rfl,?_⟩
      change Uniformly M Raw Idx Window Free Nm (fun _ => Lists M M.empty M.empty)
        (fun j => M.mem j (triple M M.empty))
      exact (many_bot rows).change (fun _ _ _ _ _ => ⟨False.elim,
        fun ⟨_,_,_,_,_,e,_⟩ => M.laws.empty_spec _ e⟩) (fun _ _ h => h.elim)
    intro i iw prev
    obtain ⟨_,_,_,rfl,rfl,rfl,ind⟩ := prev
    change Uniformly M Raw Idx Window Free Nm (fun _ => Lists M M.empty i)
      (fun j => M.mem j (triple M i)) at ind
    refine ⟨_,_,_,rfl,rfl,rfl,?_⟩
    change Uniformly M Raw Idx Window Free Nm (fun _ => Lists M M.empty (M.succ i))
      (fun j => M.mem j (M.succ (triple M i)))
    have tw : M.mem (triple M i) M.omega := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ iw))
    have eq := many_atom rows (uVariable vars M.laws.infinity.1.1) (uVariable vars tw) true
    apply (many_imp rows (many_not rows ind) eq).change
    · intro U S us f fm
      change (¬ Lists M M.empty i f → M.app f M.empty = M.app f (triple M i)) ↔ _
      constructor
      · intro tail₀
        by_cases hit : Lists M M.empty i f
        · obtain ⟨j,x,_,_,_,ji,rfl,rfl,rfl,zx,p⟩ := hit
          exact ⟨j,x,_,_,_,below_top ji,rfl,rfl,rfl,zx,p⟩
        have fg := (fm.2 _ tw).2
        rw [←tail₀ hit] at fg
        exact ⟨i,_,_,_,_,at_top _ _,rfl,rfl,rfl,(fm.2 _ M.laws.infinity.1.1).2,fg⟩
      rintro ⟨j,x,_,_,_,ji,rfl,rfl,rfl,zx,p⟩ no
      rcases (M.mem_succ _ _).mp ji with lt|rfl
      · exact (no ⟨j,x,_,_,_,lt,rfl,rfl,rfl,zx,p⟩).elim
      exact (map_at fm zx).trans (map_at fm p).symm
    intro j _ dep
    rcases dep with a|e|e
    · exact below_top a
    · exact e.symm ▸ zero_successor tw
    exact e.symm ▸ at_top M _
  obtain ⟨_,_,_,rfl,rfl,rfl,res⟩ := h _ qw
  exact res

end NodeCode
end Policies
end Arena
end IU13B1.Neeman
