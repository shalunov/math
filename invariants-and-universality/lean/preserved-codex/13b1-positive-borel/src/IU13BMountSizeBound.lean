import IU13BMountCodeSize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace HullCode
variable {f h b c d t' v' w' I' : M.obj}

open Book

/-- A least nonempty subalgebra of an internal operation table is itself
internal. Its size is bounded by that of the list-closed label stock. -/
theorem algebra (h : Local M P) (l : Bounds M P)
    (bp : M.mem B P) (ap : M.mem A P) (kp : M.mem K P) (g : Rules M B A K)
    (x : Stocked M X) (rc : RegularCut M X α H B) (w : M.mem M.omega α) :
    ∃ U, M.mem U P ∧ M.sub U A ∧ Stable M K U ∧
      (∀ L, Stable M K L → M.sub U L) ∧
      ((∃ y, M.mem y U) → ∃ f, M.mem f P ∧ M.Map f B U ∧ M.Onto f B U) := by
  obtain ⟨I,s⟩ := book h l bp ap kp
  obtain ⟨U,u,v⟩ := s.outputs h ap
  have ls := rc.lists w x.toFragment x.lists
  have core := (rc.relative_local x.toLocal w).toFiniteCore
  refine ⟨U,u,?_,s.produces g h bp ap core ls v,fun _ j => s.minimal g rc v j,?_⟩
  · intro z m
    obtain ⟨_,p⟩ := (v _).mp m
    exact (s.typed _ _ p).2
  rintro ⟨z,m⟩
  exact s.enumerates g rc v h bp u m

theorem size (h : Local M P) (l : Bounds M P)
    (bp : M.mem B P) (ap : M.mem A P) (kp : M.mem K P) (g : Rules M B A K)
    (x : Stocked M X) (rc : RegularCut M X α H B) (w : M.mem M.omega α)
    (inside : Stable M K U) (least : ∀ L, M.sub L A → Stable M K L → M.sub U L)
    (yu : M.mem y U) (αp : M.mem α P) (ep : M.mem e P) (m : M.Map e α B) (o : M.Onto e α B) :
    M.mem U P ∧ ∃ f, M.mem f P ∧ M.Map f α U ∧ M.Onto f α U := by
  obtain ⟨C,cp,ca,c,u,d⟩ := algebra h l bp ap kp g x rc w
  have e' : C = U := M.laws.ext _ _ fun z => ⟨u _ inside z,least C ca c z⟩
  subst C
  obtain ⟨s,sp,a,b⟩ := d ⟨_,yu⟩
  obtain ⟨f,fp,mf,t⟩ := h.compose αp bp cp ep sp m a
  refine ⟨cp,f,fp,mf,?_⟩
  intro i iu
  obtain ⟨z,zb,rfl⟩ := b _ iu
  obtain ⟨v,va,rfl⟩ := o _ zb
  exact ⟨v,va,t _ va⟩
end HullCode
end IU13B1.Neeman
