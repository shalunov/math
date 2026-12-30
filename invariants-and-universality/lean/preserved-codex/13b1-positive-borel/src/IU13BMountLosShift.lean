import IU13BMountLosVary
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
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem shift (lq : M.mem l Q) (ml : M.Map l κ κ) (fl : M.atPair F l I)
    (ca : M.atPair I c a) (cl : M.mem c Λ) (al : M.mem a Λ)
    (r : Columns M Q κ n C) (ms : M.Map s n P) (sa : SeedAt M C G a s) :
    ∃ C', Columns M Q κ n C' ∧ SeedAt M C' G c s ∧
      ∀ k, M.mem k κ → ∀ j, M.mem j n →
        M.app (M.app C' j) k = M.app (M.app C j) (M.app l k) := by
  obtain ⟨W,w⟩ := M.relate n Q (push Q (push κ (push G (push c (push C (push s (M.env l)))))))
    (fun v => M.Map (v 1) (v 3) (v 2) ∧ ∃ f x p,
      M.atPair (v 6) (v 0) f ∧ M.atPair (v 7) (v 0) x ∧ p = M.ordered (v 1) (v 5) ∧
      M.atPair (v 4) p x ∧ ∀ k u y, M.atPair (v 8) k u → M.atPair f u y → M.atPair (v 1) k y)
    (by sets16410)
  change M.Rel n Q W (fun j g => M.Map g κ Q ∧ ∃ f x p,
    M.atPair C j f ∧ M.atPair s j x ∧ p = M.ordered g c ∧ M.atPair G p x ∧
    ∀ k u y, M.atPair l k u → M.atPair f u y → M.atPair g k y) at w
  obtain ⟨C',v,t⟩ := select w (by
    intro j jn
    have f := r.family.2 _ jn
    obtain ⟨g,gq,m,e,q⟩ := p₀.reindex lq ml fl ca cl al f.1 (r.functions _ jn)
    have z := e.trans ((seed p₀ r al ms).mp sa _ jn)
    refine ⟨g,gq,m,_,_,_,f.2,(ms.2 _ jn).2,rfl,
      z ▸ (p₀.map.2 _ ((p₀.total gq m cl).stock p₀.terms)).2,?_⟩
    intro k u y ku uy
    have ik := (pair_domain ml ku).1
    rw [←map_at ml ku] at uy
    rw [←map_at (r.functions _ jn) uy,←q _ ik]
    exact (m.2 _ ik).2)
  have r' : Columns M Q κ n C' := ⟨v,fun _ i => (t _ i).1⟩
  refine ⟨C',r',(seed p₀ r' cl ms).mpr ?_,?_⟩
  · intro j jn
    obtain ⟨_,_,_,_,_,u,rfl,x,_⟩ := t _ jn
    exact (map_at p₀.map x).trans (map_at ms u).symm
  intro k ik j jn
  obtain ⟨m,_,_,_,f,_,_,_,e⟩ := t _ jn
  rw [←map_at r.family f] at e
  exact map_at m (e _ _ _ (ml.2 _ ik).2 ((r.functions _ jn).2 _ (ml.2 _ ik).1).2)
end Los
end IU13B1.Neeman
