import IU13BMountOrderLaws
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

namespace Capacity
open Calculus
variable {b c f h k m v' a' s' t' i' j' : M.obj}

theorem Axes.narrow (a : Axes M P ρ V d f g) (p : Local M P) (o : M.Ordinal ρ)
    (rp : M.mem ρ P) (v : Limit M P ρ) (lim : ∀ i, M.mem i ρ → M.mem (M.succ i) ρ)
    (r : M.Rel V V μ (Before M d f g)) : Narrow M P ρ V μ := by
  have typed x y (e : M.atPair μ x y) : M.mem x V ∧ M.mem y V := by
    obtain ⟨_,_,b,c,h⟩ := r.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) h
    exact ⟨b,c⟩
  refine ⟨a.well_founded o r,fun _ _ e => (typed _ _ e).1,?_,?_,?_⟩
  · intro x y u w
    exact (a.linear o u w).imp_right (Or.imp (r.2 _ _ u w).mpr (r.2 _ _ w u).mpr)
  · intro x y z e h
    obtain ⟨u,b⟩ := typed _ _ e
    have c := (typed _ _ h).2
    exact (r.2 _ _ u c).mpr (Earlier.trans o (a.high.2 _ c).1 (a.left.2 _ c).1 (a.right.2 _ c).1
      ((r.2 _ _ u b).mp e) ((r.2 _ _ b c).mp h))
  intro x xv
  have l := lim _ (a.high.2 _ xv).1
  obtain ⟨W,wp,fit,h⟩ := v.pair_room p rp l
  refine ⟨W,wp,fit,?_⟩
  intro y yx
  have yv := (typed _ _ yx).1
  have dy : M.mem (M.app d y) (M.succ (M.app d x)) := by
    apply (M.mem_succ _ _).mpr
    rcases (r.2 _ _ yv xv).mp yx with u|⟨u,_⟩
    · exact .inl u
    exact .inr u
  have b z (q : z = M.app d y ∨ M.mem z (M.app d y)) : M.mem z (M.succ (M.app d x)) :=
    q.elim (fun e => e.symm ▸ dy) (o.2.1 _ l _ dy _)
  have t := a.bound _ yv
  exact (a.read _ yv).symm ▸ h _ _ (b _ t.1) (b _ t.2)

theorem square_index (p : Local M P) (l : Bounds M P) (v : Limit M P ρ)
    (o : M.Ordinal ρ) (rp : M.mem ρ P) (wr : M.mem M.omega ρ)
    (lim : ∀ i, M.mem i ρ → M.mem (M.succ i) ρ) :
    ∃ W f, M.Product ρ ρ W ∧ M.mem f P ∧ M.Map f W ρ ∧ M.InjOn f W := by
  obtain ⟨V,vp,t⟩ := p.square rp
  obtain ⟨d,f,g,a⟩ := axes p o rp vp t
  obtain ⟨μ,mp,r⟩ := a.relation p vp
  obtain ⟨s,sp,m,i⟩ := (a.narrow p o rp v lim r).injection p l v rp o wr mp vp
  exact ⟨_,_,t,sp,m,i⟩
end Capacity
end IU13B1.Neeman
