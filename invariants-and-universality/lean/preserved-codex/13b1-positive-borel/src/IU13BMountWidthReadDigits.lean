import IU13BMountWidthAcross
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
open RankSets

def OnDigits (M : ZFCModel.{0}) (κ ρ j l r : M.obj) :=
  M.Map l κ κ ∧ M.Map r κ κ ∧ ∀ x, M.mem x ρ → ∀ y, M.mem y ρ →
    ∃ a, M.mem a ρ ∧ M.atPair (M.app j l) a x ∧ M.atPair (M.app j r) a y

theorem Kit.read_digits (kit : Kit M X Y j κ ρ I J D A E F H)
    (a : Inaccessible M δ) (v : levels M δ W) (kd : M.mem κ δ)
    (digits : OnDigits M κ ρ j l r) :
    Decoder M (M.app W δ) κ ρ E F l r := by
  obtain ⟨lm,rm,covers⟩ := digits
  have useF (g) (q : M.Map g κ κ) : M.atPair F g (M.app F g) := by
    apply (kit.pair.map.2 _ _).2
    apply (M.laws.power_spec _ _).mpr
    intro x xg
    obtain ⟨u,uk,rfl⟩ := q.1 _ xg
    exact (kit.sq _).mpr ⟨_,_,uk,(q.2 _ uk).1,rfl⟩
  have lf := useF _ lm
  have rf := useF _ rm
  have kn := v.ordinals a.1.1 (at_top _ _) _ kd
  refine ⟨rank_map_mem a v kn kn lm,rank_map_mem a v kn kn rm,lm,rm,kit.full,?_⟩
  intro x y xr yr
  obtain ⟨d,dr,dx,dy⟩ := covers _ xr _ yr
  exact ⟨_,_,_,dr,lf,rf,(kit.pair.pair kit.sq' lf kit.core.trans dr xr).mpr dx,
    (kit.pair.pair kit.sq' rf kit.core.trans dr yr).mpr dy⟩

theorem Kit.on_digits (kit : Kit M X Y j κ ρ I J D A E F H)
    (dec : Decoder M N κ ρ E F l r) :
    OnDigits M κ ρ j l r := by
  refine ⟨dec.fst,dec.snd,?_⟩
  intro x hx y hy
  obtain ⟨a,_,_,ar,lf,rf,dx,dy⟩ := dec.cover x y hx hy
  exact ⟨a,ar,(kit.pair.pair kit.sq' lf kit.core.trans ar hx).mp dx,
    (kit.pair.pair kit.sq' rf kit.core.trans ar hy).mp dy⟩
end Derived
end IU13B1.Neeman
