import IU13BMountPolicyCodeOldQuotient
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c : M.obj}
open RankSets IU16410.ZFCModel.Bank13B2
namespace Derived
variable (kit : Kit M X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)
open IU13B1.RankClock
variable {δ : M.obj} (fac : Factor M X Y j κ ρ E G P c)

include fac in
theorem Factor.ordered_of_ne {x' y' : M.obj} (tp : M.isTrans P)
    (pt : M.mem (M.ordered x y) P) (ne : x ≠ y)
    (eq : M.app c (M.ordered x y) = M.ordered x' y') :
    M.app c x = x' ∧ M.app c y = y' := by
  have s : M.mem (M.pair x x) (M.ordered x y) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have p : M.mem (M.pair x y) (M.ordered x y) := (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  have sx := tp _ pt _ s
  have px := tp _ pt _ p
  have u : M.mem x (M.pair x x) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have z : M.mem x (M.pair x y) := (M.laws.pair_spec _ _ _).mpr (.inl rfl)
  have v : M.mem y (M.pair x y) := (M.laws.pair_spec _ _ _).mpr (.inr rfl)
  have xp := tp _ px _ z
  have yp := tp _ px _ v
  have cs := (fac.member _ _ sx pt).mpr s
  have cp := (fac.member _ _ px pt).mpr p
  rw [eq] at cs cp
  have cx := (fac.member _ _ xp sx).mpr u
  have cz := (fac.member _ _ xp px).mpr z
  have cy := (fac.member _ _ yp px).mpr v
  have neq : M.app c x ≠ M.app c y := fun e => ne (fac.inj _ _ xp yp e)
  rcases (M.laws.pair_spec _ _ _).mp cp with q|q
  · rw [q] at cz cy
    exact (neq ((((M.laws.pair_spec _ _ _).mp cz).elim id id).trans
      (((M.laws.pair_spec _ _ _).mp cy).elim id id).symm)).elim
  rcases (M.laws.pair_spec _ _ _).mp cs with r|r
  · rw [r] at cx
    rw [q] at cy
    have fx := ((M.laws.pair_spec _ _ _).mp cx).elim id id
    exact ⟨fx,((M.laws.pair_spec _ _ _).mp cy).resolve_left (fun e => neq (fx.trans e.symm))⟩
  have pp := fac.inj _ _ sx px (r.trans q.symm)
  rw [←pp] at v
  exact (ne (((M.laws.pair_spec _ _ _).mp v).elim id id).symm).elim

end Derived
end IU13B1.Neeman
