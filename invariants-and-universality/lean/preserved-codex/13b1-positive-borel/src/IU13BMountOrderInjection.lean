import IU13BMountOrderProper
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

theorem Narrow.injection (n : Narrow M P ρ V μ) (p : Local M P) (b : Bounds M P)
    (v : Limit M P ρ) (rp : M.mem ρ P) (o : M.Ordinal ρ) (wr : M.mem M.omega ρ)
    (mp : M.mem μ P) (vp : M.mem V P) :
    ∃ f, M.mem f P ∧ M.Map f V ρ ∧ M.InjOn f V := by
  obtain ⟨G,B,h,j,t⟩ := n.collapse
  obtain ⟨I,ip,r⟩ := p.merge b mp vp rp
  have all x (xv : M.mem x V) : M.atPair I x (M.app G x) := by
    by_contra bad
    obtain ⟨U,u⟩ := M.cut V (push G (M.env I)) (fun s => ∃ d, M.atPair (s 1) (s 0) d ∧
      ¬ M.atPair (s 2) (s 0) d) (by sets16410)
    change ∀ i, M.mem i U ↔ M.mem i V ∧ ∃ d, M.atPair G i d ∧ ¬ M.atPair I i d at u
    obtain ⟨a,au,l⟩ := n.wf U (fun _ m => ((u _).mp m).1)
      ⟨x,(u _).mpr ⟨xv,_,(h.total _ xv).1,bad⟩⟩
    obtain ⟨av,y,e,no⟩ := (u _).mp au
    have done z (za : M.atPair μ z a) : M.atPair I z (M.app G z) :=
      Classical.byContradiction fun q => l _ ((u _).mpr
        ⟨n.dom _ _ za,_,(h.total _ (n.dom _ _ za)).1,q⟩) za
    obtain ⟨gp,sub⟩ := h.collect r p mp ip vp rp
      (fun _ _ a => (h.partial_value r a).2.1) av done
    have gr := initial_mem o (t _ av) sub (n.proper p v rp wr h r ip av done)
    apply no
    rw [←h.unique _ _ e]
    exact (r.2 _ _ av gr).mpr ⟨_,p.add _ ip _ (p.ordered (p.trans _ vp _ av) gp),
      h.partial_adjoin r o.1 av done,(M.adjoin_iff _ _ _).mpr (.inr rfl)⟩
  have m : M.Map I V ρ := by
    refine (r.map fun x xv => ?_).1
    have gr := (h.partial_value r (all _ xv)).2.1
    exact ⟨_,gr,(r.2 _ _ xv gr).mp (all _ xv),fun _ yr u =>
      (h.partial_value r ((r.2 _ _ xv yr).mpr u)).2.2.symm⟩
  exact ⟨_,ip,m,fun _ _ a d e =>
    j _ _ a d (((map_at m (all _ a)).symm.trans e).trans (map_at m (all _ d)))⟩
end Capacity
end IU13B1.Neeman
