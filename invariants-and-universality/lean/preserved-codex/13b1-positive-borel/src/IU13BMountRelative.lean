import IU13BMountTruthParameters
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

theorem downward (ax : M.mem x X) (ya : M.mem y A) (s : M.sub x y) : M.mem x A := by
  obtain ⟨i,hi,B,p,h⟩ := r.earlier ya
  exact (r.hist.read (at_top _ _) r.top ax).mpr ⟨_,hi,_,p,fun _ t => h _ (s _ t)⟩

theorem common_level (u : M.mem x A) (v : M.mem y A) :
    ∃ i, M.mem i α ∧ ∃ B, M.atPair H i B ∧ M.mem x B ∧ M.mem y B := by
  have one z (za : M.mem z A) : ∃ i, M.mem i α ∧ ∃ B, M.atPair H i B ∧ M.mem z B := by
    obtain ⟨i,hi,B,p,h⟩ := r.earlier za
    have j := r.lim _ hi
    obtain ⟨C,q⟩ := r.hist.exists_at (below_top j)
    exact ⟨_,j,_,q,(r.hist.read (below_top j) q (r.hist.trans _ r.inner _ za)).mpr
      ⟨_,at_top _ _,B,p,h⟩⟩
  obtain ⟨i,hi,B,p,b⟩ := one _ u
  obtain ⟨j,hj,C,q,c⟩ := one _ v
  rcases r.hist.ord.2.2 _ _ hi hj with rfl|lt|lt
  · have k := r.hist.unique (below_top hi) p q
    exact ⟨_,hj,_,q,k ▸ b,c⟩
  · exact ⟨_,hj,_,q,(r.hist.below (below_top hj) q lt p).2 _ b,c⟩
  exact ⟨_,hi,_,p,b,(r.hist.below (below_top hi) p lt q).2 _ c⟩

theorem map_level (h : Fragment M X) (d : M.mem D A) (b : M.mem B A)
    :
    ∃ i, M.mem i α ∧ ∃ U, M.atPair H i U ∧
      ∀ g, M.mem g X → M.Map g D B → M.mem g U := by
  obtain ⟨i,u,C,p,x,y⟩ := r.common_level d b
  have sub := r.hist.transitive (below_top u) p
  have v := r.lim _ u
  have w := r.lim _ v
  have t := r.lim _ w
  obtain ⟨J,a⟩ := r.hist.exists_at (below_top v)
  obtain ⟨K,k⟩ := r.hist.exists_at (below_top w)
  obtain ⟨U,s⟩ := r.hist.exists_at (below_top t)
  have l g (gx : M.mem g X) (mg : M.Map g D B) : M.mem g U := by
    refine (r.hist.read (below_top t) s gx).mpr ⟨_,at_top _ _,K,k,?_⟩
    intro z hz
    obtain ⟨i,di,rfl⟩ := mg.1 _ hz
    have m := sub _ x _ di
    have n := sub _ y _ (mg.2 _ di).1
    exact r.pair_next h v a k (r.pair_next h u p a m m) (r.pair_next h u p a m n)
  exact ⟨_,t,U,s,l⟩
end RegularCut
end IU13B1.Neeman
