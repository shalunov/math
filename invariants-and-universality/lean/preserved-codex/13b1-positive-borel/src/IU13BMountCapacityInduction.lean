import IU13BMountCapacityIndex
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

def Weak (M : ZFCModel.{0}) (P ρ A : M.obj) :=
  ∃ b f, M.mem b ρ ∧ M.mem f P ∧
    (∀ x, M.mem x A → ∃ y, M.mem y b ∧ M.atPair f x y) ∧
    ∀ x z y, M.atPair f x y → M.atPair f z y → x = z

theorem weak_iff (p : Local M P) (rp : M.mem ρ P) (ap : M.mem A P) :
    Weak M P ρ A ↔ Fits M P ρ A := by
  constructor
  · rintro ⟨b,f,br,fp,t,j⟩
    have bp := p.trans _ rp _ br
    obtain ⟨g,gp,m,q⟩ := p.choice (fun X k x y => graphIn M X k x y)
      (graphIn_adm M 2 4 5 (by decide) (by decide) (by decide)) _ ap _ bp _ fp (by
        intro x xa
        obtain ⟨y,yb,a⟩ := t _ xa
        exact ⟨_,yb,(graphIn_iff p.trans fp (p.trans _ ap _ xa) (p.trans _ bp _ yb)).mpr a⟩)
    have edge x (xa : M.mem x A) := (graphIn_iff p.trans fp (p.trans _ ap _ xa)
      (p.trans _ bp _ (m.2 _ xa).1)).mp (q _ xa)
    exact ⟨_,_,br,gp,m,fun x y a b' e => j _ _ _ (edge _ a) (e.symm ▸ edge _ b')⟩
  rintro ⟨b,f,br,fp,m,j⟩
  exact ⟨_,_,br,fp,fun _ u => ⟨_,m.2 _ u⟩,fun _ _ _ u v =>
    j _ _ (pair_domain m u).1 (pair_domain m v).1 ((map_at m u).trans (map_at m v).symm)⟩

theorem below (p : Local M P) (l : Bounds M P) (v : Limit M P ρ)
    (h : History M P ρ H) (ar : M.mem α ρ) (a : M.atPair H α A) : Fits M P ρ A := by
  obtain ⟨U,u⟩ := M.cut ρ (push H (push P (M.env ρ))) (fun v =>
    ∃ Y, M.atPair (v 1) (v 0) Y ∧ ¬ Weak M (v 2) (v 3) Y) (by unfold Weak; sets16410)
  change ∀ i, M.mem i U ↔ M.mem i ρ ∧ ∃ Y, M.atPair H i Y ∧ ¬ Weak M P ρ Y at u
  have w i (_ir : M.mem i ρ) Y (iy : M.atPair H i Y) :
      Weak M P ρ Y ↔ Fits M P ρ Y :=
    weak_iff p h.height (edge_mem p.trans h.book iy)
  by_contra no
  have au := (u _).mpr ⟨ar,_,a,fun t => no ((w _ ar _ a).mp t)⟩
  obtain ⟨i,iu,t⟩ := M.laws.foundation _ (nonempty_set au)
  obtain ⟨ir,Y,iy,bad⟩ := (u _).mp iu
  have ih j (ji : M.mem j i) Z (jz : M.atPair H j Z) : Fits M P ρ Z := by
    have jr := h.ord.1 _ ir _ ji
    apply (w _ jr _ jz).mp
    exact Classical.byContradiction fun b => t _ ji ((u _).mpr ⟨jr,_,jz,b⟩)
  obtain ⟨G,g⟩ := layers p l v h.ord.1 h.height (h.lower ir) iy ih
  obtain ⟨b,br,s,k⟩ := g.bound p h.ord h.height v ir
  obtain ⟨W,wp,fit,pair⟩ := v.pair_room p h.height br
  obtain ⟨e,ep,m,d⟩ := g.index p h.height (h.lower ir) iy wp
    (fun j ji _ _ z y yb => pair j y (s _ ji) (k _ ji _ _ z _ yb))
  exact bad ((w _ ir _ iy).mpr (fit.pull p h.height (edge_mem p.trans h.book iy) wp ep m d))
end Capacity
end IU13B1.Neeman
