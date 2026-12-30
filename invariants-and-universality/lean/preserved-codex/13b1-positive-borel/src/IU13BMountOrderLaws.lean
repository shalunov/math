import IU13BMountOrderTest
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

theorem Earlier.trans (o : M.Ordinal ρ)
    (ir : M.mem i ρ) (jr : M.mem j ρ) (kr : M.mem k ρ)
    (l : Earlier M a b c x y z) (r : Earlier M x y z i j k) :
    Earlier M a b c i j k := by
  rcases l with u|⟨rfl,h⟩
  · rcases r with v|⟨rfl,_⟩
    · exact .inl (o.2.1 _ ir _ v _ u)
    exact .inl u
  rcases r with u|⟨rfl,h'⟩
  · exact .inl u
  refine .inr ⟨rfl,?_⟩
  rcases h with v|⟨rfl,w⟩
  · rcases h' with v'|⟨rfl,_⟩
    · exact .inl (o.2.1 _ jr _ v' _ v)
    exact .inl v
  rcases h' with v'|⟨rfl,w'⟩
  · exact .inl v'
  exact .inr ⟨rfl,o.2.1 _ kr _ w' _ w⟩

theorem Axes.linear (a : Axes M P ρ V d f g) (o : M.Ordinal ρ)
    (u : M.mem x V) (v : M.mem y V) :
    x = y ∨ Before M d f g x y ∨ Before M d f g y x := by
  rcases o.2.2 _ _ (a.high.2 _ u).1 (a.high.2 _ v).1 with h|h|h
  · rcases o.2.2 _ _ (a.left.2 _ u).1 (a.left.2 _ v).1 with i|i|i
    · rcases o.2.2 _ _ (a.right.2 _ u).1 (a.right.2 _ v).1 with j|j|j
      · exact .inl ((a.read _ u).trans (by rw [i,j]; exact (a.read _ v).symm))
      · exact .inr (.inl (.inr ⟨h,.inr ⟨i,j⟩⟩))
      exact .inr (.inr (.inr ⟨h.symm,.inr ⟨i.symm,j⟩⟩))
    · exact .inr (.inl (.inr ⟨h,.inl i⟩))
    exact .inr (.inr (.inr ⟨h.symm,.inl i⟩))
  · exact .inr (.inl (.inl h))
  exact .inr (.inr (.inl h))

theorem Axes.well_founded (a : Axes M P ρ V d f g) (o : M.Ordinal ρ)
    (r : M.Rel V V μ (Before M d f g)) : InternallyWellFounded M V μ := by
  intro B sub ne
  obtain ⟨C,s,hc,l⟩ := min_fiber o a.high sub ne
  obtain ⟨D,t,hd,m⟩ := min_fiber o a.left (fun i u => sub _ (s i u)) hc
  obtain ⟨E,w,⟨x,hx⟩,n⟩ := min_fiber o a.right (fun i u => sub _ (s _ (t i u))) hd
  have xd := w x hx
  have xc := t x xd
  have xb := s x xc
  refine ⟨x,xb,?_⟩
  intro y yb yx
  rcases (r.2 _ _ (sub _ yb) (sub _ xb)).mp yx with p|⟨p,q⟩
  · exact (l _ _ xc yb).2 p
  have yc := (l _ _ xc yb).1.mp p.symm
  rcases q with h|⟨h,k⟩
  · exact (m _ _ xd yc).2 h
  exact (n _ _ hx ((m _ _ xd yc).1.mp h.symm)).2 k
end Capacity
end IU13B1.Neeman
