import LoomConnections
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {I : Set V.obj} {Γ : V.obj} {θ ζ : Formula}

theorem network_rank {T₁ : V.obj} (it : Iteration V P L T D₀) (m : V.Map b V.omega A)
    (h : Network V ζ Γ P b X Y T₁ S) (e : Inclusion V E) : Ranked E (e.j S) := by
  intro D sub y
  by_cases v : ∃ i, V.mem i V.omega ∧ E.mem (e.j i) D ∧ ¬ V.mem (V.app b i) P
  · obtain ⟨i,u,d,q⟩ := v
    refine ⟨_,d,?_⟩
    intro j z r
    obtain ⟨j,w,rfl⟩ := (digit e _).mp (sub _ r)
    exact q (((h.2.2.2 _ _ u w).mp ((e.graph _ _ _).mp z)).1)
  have ok (i) (n : V.mem i V.omega) (l : E.mem (e.j i) D) :
      V.mem (V.app b i) P := Classical.byContradiction fun t => v ⟨i,n,l,t⟩
  let R := V.succ V.omegaTwo
  obtain ⟨Z,z⟩ := V.relate R V.omega (V.env b) (fun s =>
    ∃ p, V.atPair (s 2) (s 1) p ∧ early V p (s 0)) (by unfold early support; int16410)
  have u (a i) (c : V.mem a R) (n : V.mem i V.omega) :
      E.atPair (e.j Z) (e.j a) (e.j i) ↔ early V (V.app b i) a := by
    rw [e.graph,z.2 _ _ c n]
    simp only [push,env]
    exact ⟨fun ⟨_,l,d⟩ => (map_at m l).symm ▸ d,fun t => ⟨_,(m.2 _ n).2,t⟩⟩
  obtain ⟨J,k⟩ := E.cut (e.j R) (push D (E.env (e.j Z)))
    (fun s => ∃ i, E.mem i (s 1) ∧ E.atPair (s 2) (s 0) i) (by int16410)
  change ∀ a, E.mem a J ↔ E.mem a (e.j R) ∧ ∃ i, E.mem i D ∧ E.atPair (e.j Z) a i at k
  obtain ⟨i,d⟩ := y
  obtain ⟨i',n,rfl⟩ := (digit e _).mp (sub _ d)
  obtain ⟨_,_,l,j⟩ := it.supports _ (ok _ n d)
  have a₀ := end_mem V V.omegaTwo
  have t := (k _).mpr ⟨(e.mem _ _).mpr a₀,_,d,(u _ _ a₀ n).mpr fun _ q => l _ ((j _).mp q)⟩
  obtain ⟨a,y,t₀⟩ := E.laws.foundation J fun r => E.laws.empty_spec _ (r ▸ t)
  obtain ⟨s,x,x₀,p⟩ := (k _).mp y
  obtain ⟨a',c,rfl⟩ := (e.members _ _).mp s
  obtain ⟨x',x₁,rfl⟩ := (digit e _).mp (sub _ x₀)
  refine ⟨_,x₀,?_⟩
  intro j o d₀
  obtain ⟨j',j₀,rfl⟩ := (digit e _).mp (sub _ d₀)
  obtain ⟨p₀,_,r,x₂,j₂⟩ := (h.2.2.2 _ _ x₁ j₀).mp ((e.graph _ _ _).mp o)
  obtain ⟨_,_,l₀,b₀⟩ := it.supports _ p₀
  have v₀ : V.mem r R := (V.mem_succ _ _).mpr (.inl (l₀ _ ((b₀ _).mp x₂)))
  exact t₀ _ ((e.mem _ _).mpr ((u _ _ c x₁).mp p _ x₂))
    ((k _).mpr ⟨(e.mem _ _).mpr v₀,_,d₀,(u _ _ v₀ j₀).mpr j₂⟩)

end IU13B2.Dyadic.InternalTree.Loom
