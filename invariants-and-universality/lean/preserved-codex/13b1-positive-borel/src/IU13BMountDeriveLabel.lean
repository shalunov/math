import IU13BMountDeriveSort
import IU13BMountDeriveUnzip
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

def SmallDigits (M : ZFCModel.{0}) (κ l r : M.obj) : Prop :=
  ∀ m, M.mem m κ → ∀ a, M.mem a m → ∀ b, M.mem b m →
    ∃ d, M.mem d κ ∧ M.atPair l d a ∧ M.atPair r d b ∧
      ∀ t, M.mem t d → ∃ x, M.mem x m ∧ ∃ y, M.mem y m ∧
        M.atPair l t x ∧ M.atPair r t y ∧
        ∀ u, M.mem u d → M.atPair l u x → M.atPair r u y → t = u

theorem square_labels (h : Inaccessible M κ) (sq : M.Product κ κ I) :
    ∃ g, M.Map g I κ ∧ M.InjOn g I ∧ ∀ m, M.mem m κ → ∀ a b, M.mem a m → M.mem b m →
      ∃ d, M.mem d κ ∧ M.atPair g (M.ordered a b) d ∧
        ∀ t, M.mem t d → ∃ x y, M.mem x m ∧ M.mem y m ∧ M.atPair g (M.ordered x y) t := by
  obtain ⟨R,w,inward⟩ := sort_square h.1.1 sq
  obtain ⟨g,p⟩ := IU13B1.RankClock.Rule5.Labels.initial_labels w h.1.1 (by
    intro z hz B sub lt big
    obtain ⟨a,b,ak,bk,rfl⟩ := (sq _).mp hz
    obtain ⟨m,mk,am,bm⟩ := room_two h ak bk
    obtain ⟨J,e⟩ := M.cartesian m m
    exact little_square h mk e (ZFCModel.trans big (sub_bound fun y hy =>
      (e _).mpr (inward m mk a b am bm y (sub _ hy) (lt _ hy)))))
  refine ⟨g,p.2.1,p.inj w,?_⟩
  intro m mk a b am bm
  have z := p.2.1.2 _ ((sq _).mpr ⟨_,_,h.1.1.1 _ mk _ am,h.1.1.1 _ mk _ bm,rfl⟩)
  refine ⟨_,z.1,z.2,?_⟩
  intro t td
  obtain ⟨y,lt,yt⟩ := (p.2.2 _ _ z.2).2 _ td
  obtain ⟨x,y',xm,ym,rfl⟩ := inward _ mk _ _ am bm _ (pair_domain p.2.1 yt).1 lt
  exact ⟨_,_,xm,ym,yt⟩

theorem small_digits (h : Inaccessible M κ) (sq : M.Product κ κ I) :
    ∃ l r, M.Map l κ κ ∧ M.Map r κ κ ∧ SmallDigits M κ l r := by
  obtain ⟨g,f,i,e⟩ := square_labels h sq
  obtain ⟨l,r,lm,rm,read⟩ := unzip_labels sq f i
  refine ⟨l,r,lm,rm,?_⟩
  intro m mk a am b bm
  obtain ⟨d,dk,dp,cover⟩ := e _ mk _ _ am bm
  have sub := h.1.1.1 _ mk
  obtain ⟨la,rb⟩ := read _ _ _ dp (sub _ am) (sub _ bm)
  refine ⟨_,dk,la,rb,?_⟩
  intro t td
  obtain ⟨x,y,xm,ym,xy⟩ := cover _ td
  obtain ⟨lx,ry⟩ := read _ _ _ xy (sub _ xm) (sub _ ym)
  refine ⟨_,xm,_,ym,lx,ry,?_⟩
  intro u ud ux uy
  obtain ⟨v,w,vm,wm,vw⟩ := cover _ ud
  obtain ⟨lv,rw⟩ := read _ _ _ vw (sub _ vm) (sub _ wm)
  have xv := (map_at lm ux).symm.trans (map_at lm lv)
  have yw := (map_at rm uy).symm.trans (map_at rm rw)
  subst v w
  exact (map_at f xy).symm.trans (map_at f vw)

end Derived
end IU13B1.Neeman
