import IU13BMountDeriveInstall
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

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}
open IU13B1.RankClock
variable {Signed Ambient Wr : M.obj}

/-- The same witness and the same sequence table as the selected move.
The ordinal sections and the tuple sections have distinct domains. -/
structure Selected (M : ZFCModel.{0})
    (Ambient δ W θ κ ρ Signed L B K R Y j E F H : M.obj) : Prop where
  height : levels M θ R
  trans : M.isTrans Y
  arrow : Elementary M (M.app R θ) Y j
  fixed : ∀ n, M.mem n κ → M.app j n = n
  jump : M.mem (supportCutoff ρ) (M.app j κ)
  inside : M.sub (M.app R (supportCutoff ρ)) Y
  agreement : ∀ x, M.mem x (M.app R (supportCutoff ρ)) →
      (M.mem x Signed ↔ M.mem x (M.app j Signed))
  finite : Written M (M.app R θ) Y j (M.app W δ) κ ρ E F H K
  tower : ∃ N T I U, Arity M κ ρ j N T I U K ∧
    Rule5.DerivedTowerSections M Ambient κ ρ N T j K
  unary : ∀ D a, M.sub D κ → M.mem a ρ →
    (Rule5.Scope.SeedMember M Ambient M.empty M.one K D a ↔ M.mem a (M.app E D))
  reading : ∀ i, M.mem i ρ → ∀ p, M.mem p (M.app B i) ↔
    M.mem p (M.app L i) ∧ M.mem p (M.app j (M.app B κ))

theorem selected_tower (a : Inaccessible M δ) (v : levels M δ W)
    (cf : M.Cofinality θ θ) (dt : M.mem δ θ)
    (kd : M.mem κ δ) (rd : M.mem ρ δ) (kr : M.mem κ ρ) (wk : M.mem M.omega κ)
    (h : Rule5.DerivedSignedStrength M Ambient δ W θ κ ρ Signed L B K) :
    ∃ R Y j E F H, Selected M Ambient δ W θ κ ρ Signed L B K R Y j E F H := by
  obtain ⟨R,Y,j,A,N,T,Wr,U,I,r,_,ty,el,_,kx,fix,jump,inside,agree,
    _,_,_,km,_,_,_,nm,_,old,new,tower,sections,_,_,_,_,seed,_,read⟩ := h
  have o := cf.1.1
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [←r.agree v o (below_top dt) (at_top _ _)]
    exact r.mono o (at_top _ _) dt
  have q := initial_stock cf (o.1 _ dt _ a.2.1) r
  have lst := ext_lists a o r dt rd ((ord_mem a.1.1 rd).1 _ kr _ wk) inside
  have jo := el.map_ordinal ty kx (ord_mem a.1.1 kd)
  have b : M.mem ρ (supportCutoff ρ) := below_top (below_top (at_top _ _))
  have sub : M.sub ρ (M.app j κ) := jo.1 _ (jo.1 _ jump _ b)
  have ar : Arity M κ ρ j N T I U K := ⟨tower,fun n nw => (nm.2 n nw).2,old,new⟩
  obtain ⟨E,F,H,w⟩ := ar.install a v kd rd wk el q.toFiniteCore ty inc sub fix lst nm km
  obtain ⟨_,_,_,_,kit⟩ := w.kit
  exact ⟨R,Y,j,E,F,H,r,ty,el,fix,jump,inside,agree,w,⟨N,T,I,U,ar,sections⟩,
    fun D u d i => (seed D u d i).trans ((kit.unary.read D u d).trans (and_iff_right i)).symm,
    fun i ir => (read i ir).2.2.2⟩

end Derived
end IU13B1.Neeman
