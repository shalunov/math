import IU13BMountCapacityLayer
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

structure Layers (M : ZFCModel.{0}) (P ρ α H G : M.obj) : Prop where
  inside : M.mem G P
  graph : ∃ W, M.Map G α W
  code : ∀ i, M.mem i α → ∃ b f, M.mem b ρ ∧ M.mem f P ∧ M.app G i = M.ordered b f ∧
    ∀ A, M.atPair H i A → Labels M P A b f

theorem layers (p : Local M P) (l : Bounds M P) (v : Limit M P ρ)
    (vord : M.isTrans ρ) (rp : M.mem ρ P) (h : History M P α H) (top : M.atPair H α D)
    (ih : ∀ i, M.mem i α → ∀ A, M.atPair H i A → Fits M P ρ A) :
    ∃ G, Layers M P ρ α H G := by
  have dp := edge_mem p.trans h.book top
  obtain ⟨U,up,g⟩ := p.internal_power dp
  obtain ⟨V,vp,r⟩ := pair_box p l up rp
  obtain ⟨W,wp,z⟩ := p.internal_power vp
  obtain ⟨S,sp,k⟩ := pair_box p l rp wp
  have t := p.ordered h.book rp
  obtain ⟨G,gp,m,e⟩ := p.choice _ (layer_adm M) _ h.height _ sp _ t (by
    intro i ia
    have ip := p.trans _ h.height _ ia
    obtain ⟨A,a⟩ := h.exists_at (below_top ia)
    have ap := edge_mem p.trans h.book a
    obtain ⟨B,bp,q⟩ := p.internal_power ap
    obtain ⟨b,f,br,fp,mf,inj⟩ := v.strong A ap (ih i ia _ a) _ bp q
    have b' := p.trans _ rp _ br
    have fw : M.mem f W := by
      refine (z _).mpr ⟨fp,?_⟩
      intro x xf
      obtain ⟨y,yb,rfl⟩ := mf.1 _ xf
      obtain ⟨yp,sub⟩ := (q _).mp yb
      have ad := (h.below (at_top _ _) top ia a).2
      have yu := (g _).mpr ⟨yp,fun _ ya => ad _ (sub _ ya)⟩
      exact r _ _ yu (vord _ br _ (mf.2 _ yb).1)
    exact ⟨_,k _ _ br fw,_,h.book,_,rp,(ordered_in_iff p.trans t h.book rp).mpr rfl,
      _,ap,(graphIn_iff p.trans h.book ip ap).mpr a,_,b',br,_,fp,
      (ordered_in_iff p.trans (p.ordered b' fp) b' fp).mpr rfl,power_labels p b' fp q mf inj⟩)
  refine ⟨G,gp,⟨_,m⟩,?_⟩
  intro i ia
  obtain ⟨_,u,_,w,o,A,ap,a,b,bp,br,f,fp,c,d⟩ := e i ia
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) ((ordered_in_iff p.trans t u w).mp o)
  have y := (graphIn_iff p.trans h.book (p.trans _ h.height _ ia) ap).mp a
  exact ⟨_,_,br,fp,(ordered_in_iff p.trans (p.trans _ sp _ (m.2 _ ia).1) bp fp).mp c,
    fun _ a' => h.unique (below_top ia) y a' ▸ d⟩
end Capacity
end IU13B1.Neeman
