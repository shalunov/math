import IU13BMountCapacityBound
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

def Number (M : ZFCModel.{0}) : Test M := fun P G x t =>
  ∃ i, M.mem i P ∧ ∃ y, M.mem y P ∧ OrderedIn M P t i y ∧
  ∃ d, M.mem d P ∧ graphIn M P G i d ∧
  ∃ b, M.mem b P ∧ ∃ f, M.mem f P ∧ OrderedIn M P d b f ∧ graphIn M P f x y

theorem number_adm (M : ZFCModel.{0}) : AdmittedTest M (Number M) := by
  have a := ordered_wide M 5 6 7 (by decide) (by decide) (by decide)
  have b := ordered_wide M 8 9 10 (by decide) (by decide) (by decide)
  have g := graphIn_adm_wide M 16 2 6 8 (by decide) (by decide) (by decide)
  have e := graphIn_adm_wide M 16 10 4 7 (by decide) (by decide) (by decide)
  exact ((a.and ((g.and (((b.and e).some 10).some 9)).some 8)).some 7).some 6

theorem Layers.index (l : Layers M P ρ α H G) (p : Local M P) (rp : M.mem ρ P)
    (h : History M P α H) (top : M.atPair H α D) (wp : M.mem W P)
    (room : ∀ i, M.mem i α → ∀ a f, M.app G i = M.ordered a f →
      ∀ y, M.mem y a → M.atPair W i y) :
    ∃ e, M.mem e P ∧ M.Map e D W ∧ M.InjOn e D := by
  have dp := edge_mem p.trans h.book top
  obtain ⟨_,m⟩ := l.graph
  obtain ⟨e,ep,mf,k⟩ := p.choice _ (number_adm M) _ dp _ wp _ l.inside (by
    intro x xd
    have xp := p.trans _ dp _ xd
    obtain ⟨i,ia,A,a,sub⟩ := (h.read (at_top _ _) top xp).mp xd
    obtain ⟨b,f,br,fp,t,z⟩ := l.code _ ia
    obtain ⟨y,yp,yb,q⟩ := (z _ a).1 _ xp ((sub_iff p.trans xp).mpr sub)
    have ip := p.trans _ h.height _ ia
    have u := (m.2 _ ia).2
    have d := edge_mem p.trans l.inside u
    exact ⟨_,room i ia b f t y yb,_,ip,_,yp,(ordered_in_iff p.trans (p.ordered ip yp) ip yp).mpr rfl,
      _,d,(graphIn_iff p.trans l.inside ip d).mpr u,_,p.trans _ rp _ br,_,fp,
      (ordered_in_iff p.trans d (p.trans _ rp _ br) fp).mpr t,q⟩)
  refine ⟨_,ep,mf,?_⟩
  intro x y xd yd eq
  obtain ⟨i,ip,z,zp,o,d,d',u,b,b',f,f',v,q⟩ := k _ xd
  obtain ⟨_,i',_,z',o',_,d'',u',_,b'',_,f'',v',q'⟩ := k _ yd
  have t := (ordered_in_iff p.trans (p.trans _ wp _ (mf.2 _ xd).1) ip zp).mp o
  have t' := (ordered_in_iff p.trans (p.trans _ wp _ (mf.2 _ yd).1) i' z').mp o'
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (t.symm.trans (eq.trans t'))
  have gi := (graphIn_iff p.trans l.inside ip d').mp u
  have ia := (pair_domain m gi).1
  have a := (map_at m gi).trans ((ordered_in_iff p.trans d' b' f').mp v)
  have a' := (map_at m ((graphIn_iff p.trans l.inside ip d'').mp u')).trans
    ((ordered_in_iff p.trans d'' b'' f'').mp v')
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (a.symm.trans a')
  obtain ⟨_,_,_,_,a'',r⟩ := l.code _ ia
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (a.symm.trans a'')
  obtain ⟨A,at'⟩ := h.exists_at (below_top ia)
  exact (r _ at').2 _ (p.trans _ dp _ xd) _ (p.trans _ dp _ yd) _ zp q q'
end Capacity
end IU13B1.Neeman
