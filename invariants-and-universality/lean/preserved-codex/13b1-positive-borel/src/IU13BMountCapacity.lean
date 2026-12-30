import IU13BMountReturned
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

def Fits (M : ZFCModel.{0}) (P ρ A : M.obj) :=
  ∃ b f, M.mem b ρ ∧ M.mem f P ∧ M.Map f A b ∧ M.InjOn f A

/-- Relative forms of regularity and closure of smaller sizes under
power sets. The power set here is taken in the indicated carrier. -/
structure Limit (M : ZFCModel.{0}) (P ρ : M.obj) : Prop where
  regular : ∀ b, M.mem b ρ → NoCofinalMap M P b ρ
  strong : ∀ A, M.mem A P → Fits M P ρ A → ∀ W, M.mem W P → PowAt M P A W → Fits M P ρ W

theorem Fits.pull (p : Local M P) (rp : M.mem ρ P) (ap : M.mem A P) (bp : M.mem B P)
    (fp : M.mem f P) (m : M.Map f A B) (i : M.InjOn f A) (v : Fits M P ρ B) :
    Fits M P ρ A := by
  obtain ⟨b,g,br,gp,n,j⟩ := v
  obtain ⟨u,up,um,r⟩ := p.compose ap bp (p.trans _ rp _ br) fp gp m n
  exact ⟨_,_,br,up,um,fun x y hx hy e => i _ _ hx hy
    (j _ _ (m.2 _ hx).1 (m.2 _ hy).1 (((r _ hx).symm.trans e).trans (r _ hy)))⟩

theorem Fits.ordinal (p : Local M P) (rp : M.mem ρ P) (br : M.mem b ρ) :
    Fits M P ρ b := by
  have bp := p.trans _ rp _ br
  obtain ⟨f,fp,m,e⟩ := p.choice (fun _ _ x y => y = x) (equal M 5 4) _ bp _ bp _ bp (fun x i => ⟨x,i,rfl⟩)
  exact ⟨b,f,br,fp,m,fun x y hx hy t => ((e _ hx).symm.trans t).trans (e _ hy)⟩

theorem Limit.pair_room (h : Limit M P ρ) (p : Local M P) (rp : M.mem ρ P)
    (br : M.mem b ρ) : ∃ W, M.mem W P ∧ Fits M P ρ W ∧
      ∀ i j, M.mem i b → M.mem j b → M.atPair W i j := by
  have bp := p.trans _ rp _ br
  obtain ⟨U,u,q⟩ := p.internal_power bp
  obtain ⟨W,w,t⟩ := p.internal_power u
  have s := h.strong U u (h.strong b bp (Fits.ordinal p rp br) U u q) W w t
  refine ⟨_,w,s,?_⟩
  have pair x y (a : M.mem x b) (d : M.mem y b) : M.mem (M.pair x y) U := by
    refine (q _).mpr ⟨p.pair (p.trans _ bp _ a) (p.trans _ bp _ d),?_⟩
    intro z e
    rcases (M.laws.pair_spec _ _ _).mp e with rfl|rfl
    · exact a
    exact d
  intro x y a d
  refine (t _).mpr ⟨p.ordered (p.trans _ bp _ a) (p.trans _ bp _ d),?_⟩
  intro z e
  rcases (M.laws.pair_spec _ _ _).mp e with rfl|rfl
  · exact pair _ _ a a
  exact pair _ _ a d
end Capacity
end IU13B1.Neeman
