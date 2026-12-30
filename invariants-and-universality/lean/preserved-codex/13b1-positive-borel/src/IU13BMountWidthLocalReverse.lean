import IU13BMountWidthLocalShape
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
def ReverseAt (M : ZFCModel.{0}) (X S a : M.obj) :=
  ∃ i, M.mem i X ∧ ∃ y, M.mem y X ∧ OrderedIn M X a i y ∧ graphIn M X S y i

theorem reverse_adm (M : ZFCModel.{0}) :
    Adm M (fun X v => ReverseAt M X (v 2) (v 4)) := by
  have a := ordered_test M 4 0 1 (by decide) (by decide) (by decide)
  have b := graphIn_adm M 2 1 0 (by decide) (by decide) (by decide)
  refine (((a.and b).some 1).some 0).congr ?_
  intro X v
  simp (disch := decide) only [ReverseAt,Function.update_self,Function.update_of_ne]

theorem local_reverse (core : Local M X)
    (kx : M.mem κ X) (ix : M.mem I X) (sx : M.mem S X) (sq : M.Product κ κ I) :
    ∃ U, M.mem U X ∧ M.sub U I ∧
      ∀ i y, M.mem i κ → M.mem y κ → (M.atPair U i y ↔ M.atPair S y i) := by
  obtain ⟨U,ux,r⟩ := core.sep ix sx _ (reverse_adm M)
  refine ⟨U,ux,fun _ h => ((r _).mp h).1,?_⟩
  intro i y ik yk
  have u := core.trans _ kx _ ik
  have v := core.trans _ kx _ yk
  have p := core.ordered u v
  apply (r _).trans
  constructor
  · rintro ⟨_,a,ax,b,bx,h,t⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff core.trans p ax bx).mp h)
    exact (graphIn_iff core.trans sx v u).mp t
  intro pair
  exact ⟨(sq _).mpr ⟨i,y,ik,yk,rfl⟩,i,u,y,v,(ordered_in_iff core.trans p u v).mpr rfl,
    (graphIn_iff core.trans sx v u).mpr pair⟩
end Derived
end IU13B1.Neeman
