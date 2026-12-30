import IU13BMountDeriveUpDigits
import IU13BMountDeriveInnerDigits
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

open IU16410.ZFCModel.Bank13B2

theorem Kit.decoder (w₀ : Kit M X Y j κ ρ I J D A E F H)
    (a : Inaccessible M δ) (v : levels M δ W) (kd : M.mem κ δ)
    (k : Inaccessible M κ) (z : Inaccessible M ρ) :
    ∃ l r, Decoder M (M.app W δ) κ ρ E F l r := by
  obtain ⟨l,r,lm,rm,p⟩ := small_digits k w₀.sq
  have useF (g) (q : M.Map g κ κ) : M.atPair F g (M.app F g) := by
    apply (w₀.pair.map.2 _ _).2
    apply (M.laws.power_spec _ _).mpr
    intro x xg
    obtain ⟨u,uk,rfl⟩ := q.1 _ xg
    exact (w₀.sq _).mpr ⟨_,_,uk,(q.2 _ uk).1,rfl⟩
  have lf := useF _ lm
  have rf := useF _ rm
  have tx := w₀.core.trans
  have p' := under_digits w₀.elem tx w₀.trans w₀.crit
    (w₀.pair.edge lf tx).1 (w₀.pair.edge rf tx).1 p
  have o := w₀.elem.map_ordinal w₀.trans w₀.crit k.1.1
  have kn := v.ordinals a.1.1 (at_top _ _) _ kd
  refine ⟨l,r,rank_map_mem a v kn kn lm,rank_map_mem a v kn kn rm,lm,rm,w₀.full,?_⟩
  intro x y xr yr
  obtain ⟨d,dr,dx,dy⟩ := inside_digits o w₀.below z p' xr yr
  exact ⟨_,_,_,dr,lf,rf,(w₀.pair.pair w₀.sq' lf tx dr xr).mpr dx,
    (w₀.pair.pair w₀.sq' rf tx dr yr).mpr dy⟩

theorem Written.tables (p : Written M X Y j (M.app W δ) κ ρ E F H K)
    (a : Inaccessible M δ) (v : levels M δ W) (kd : M.mem κ δ)
    (k : Inaccessible M κ) (z : Inaccessible M ρ) :
    ∃ l r, SourceTables M (M.app W δ) κ ρ E F H K l r := by
  obtain ⟨_,_,_,_,kit⟩ := p.kit
  obtain ⟨l,r,d⟩ := kit.decoder a v kd k z
  exact ⟨_,_,p.crit,p.supp,p.unary,p.binary,p.ternary,p.book,p.domains,d,
    p.boolean,p.normal,p.cylinders,p.complete⟩

end Derived
end IU13B1.Neeman
