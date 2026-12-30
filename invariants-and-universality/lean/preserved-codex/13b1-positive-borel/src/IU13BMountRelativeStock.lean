import IU13BMountRelative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace RegularCut
variable (r : RegularCut M X α H A)
include r

theorem stock (h : Local M X) (w : M.mem M.omega α) : Stocks M A := by
  have sub := h.trans _ r.inner
  refine ⟨⟨r.hist.transitive (at_top _ _) r.top,r.ordinals _ w,?_⟩,?_,?_⟩
  · intro a ha b hb
    obtain ⟨i,k,B,p,x,y⟩ := r.common_level ha hb
    have t := r.hist.transitive (below_top k) p
    refine (r.hist.read (at_top _ _) r.top (h.add _ (sub _ ha) _ (sub _ hb))).mpr
      ⟨_,k,B,p,?_⟩
    intro z u
    exact ((M.adjoin_iff _ _ _).mp u).elim (t _ x _) (fun e => e.symm ▸ y)
  · intro a ha
    obtain ⟨C,cx,g⟩ := h.powers _ (sub _ ha)
    obtain ⟨i,k,B,p,ab⟩ := r.earlier ha
    have j := r.lim _ k
    obtain ⟨U,v⟩ := r.hist.exists_at (below_top j)
    refine ⟨C,(r.hist.read (at_top _ _) r.top cx).mpr ⟨_,j,_,v,?_⟩,fun s l => g _ (sub _ l)⟩
    intro s sc
    have sx := h.trans _ cx _ sc
    exact (r.hist.read (below_top j) v sx).mpr
      ⟨i,at_top _ _,B,p,fun _ y => ab _ (((g _ sx).mp sc) _ y)⟩
  intro d hd b hb
  obtain ⟨C,cx,g⟩ := h.spaces _ (sub _ hd) _ (sub _ hb)
  obtain ⟨i,k,U,v,sm⟩ := r.map_level h.toFragment hd hb
  refine ⟨C,(r.hist.read (at_top _ _) r.top cx).mpr ⟨_,k,_,v,?_⟩,fun f l => g _ (sub _ l)⟩
  intro f fc
  have fx := h.trans _ cx _ fc
  exact sm _ fx ((g _ fx).mp fc)

theorem trims (h : Local M X) : Domains M A := by
  have sub := h.trans _ r.inner
  intro k ka l la g ga
  obtain ⟨d,dx,p⟩ := h.domains _ (sub _ ka) _ (sub _ la) _ (sub _ ga)
  exact ⟨d,r.downward dx ka (fun _ a => ((p _).mp a).1),p⟩
end RegularCut
end IU13B1.Neeman
