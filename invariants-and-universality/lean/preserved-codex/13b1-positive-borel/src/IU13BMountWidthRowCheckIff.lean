import IU13BMountWidthRowCheck
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
theorem row_check_iff (m : FiniteCore M X) (sx : M.mem S X) (ux : M.mem U X)
    (p : Shape) (v : Row M) (h : Within M X v) :
    RowCheck M p X (M.ordered S U) (M.ordered (M.ordered (v 0) (v 1)) (v 2)) ↔
      p.test M S U v := by
  have a := m.ordered sx ux
  have b := m.ordered (h 0) (h 1)
  have i := m.ordered b (h 2)
  have ev : Neeman.triple M (v 0) (v 1) (v 2) = v := by
    funext j
    fin_cases j <;> rfl
  rw [←p.absolute m sx ux h]
  constructor
  · rintro ⟨S',ss,U',uu,pair,r,rx,s,sx',t,tx,l,lx,first,last,yes⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff m.trans a ss uu).mp pair)
    obtain ⟨eq,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff m.trans i lx tx).mp last)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (eq.trans ((ordered_in_iff m.trans lx rx sx').mp first))
    rwa [ev] at yes
  intro yes
  exact ⟨_,sx,_,ux,(ordered_in_iff m.trans a sx ux).mpr rfl,_,h 0,_,h 1,_,h 2,_,b,
    (ordered_in_iff m.trans b (h 0) (h 1)).mpr rfl,
    (ordered_in_iff m.trans i b (h 2)).mpr rfl,ev.symm ▸ yes⟩
end Derived
end IU13B1.Neeman
