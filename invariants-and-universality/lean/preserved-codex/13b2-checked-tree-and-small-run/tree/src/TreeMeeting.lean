import TreeReadMaster
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open IU11121.Forcing IU11121.Extension Cross StemCode
namespace Reading
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}
variable {π τ ρ₀ δ₀ γ₀ : V.obj}

open Fragment

def Fork (V : ZFCModel.{0}) (P L p q D : V.obj) :=
  ∀ z, V.mem z D ↔ V.mem z P ∧ ((V.atPair L z p ∧ V.atPair L z q) ∨
    ¬ ∃ u, V.mem u P ∧ V.atPair L u z ∧ V.atPair L u p ∧ V.atPair L u q)

def Tests (V : ZFCModel.{0}) (P L A : V.obj) :=
  ∀ p q, V.mem p A → V.mem q A → ∃ D, V.mem D A ∧ Fork V P L p q D

theorem tests (l : Universe V k χ H) (i : V.mem P H) (L : V.obj) :
    Enough V H (Tests V P L) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (push P (V.env L))
    (fun s => ∃ p q, s 0 = V.ordered p q ∧ Fork V (s 2) (s 3) p q (s 1))
    (by unfold Fork; int16410)
  apply (Fragment.collect t r).apply
  intro A _ h p q u v
  obtain ⟨D,d⟩ := V.cut P (push P (push L (push p (V.env q)))) (fun s =>
    (V.atPair (s 2) (s 0) (s 3) ∧ V.atPair (s 2) (s 0) (s 4)) ∨
      ¬ ∃ a, V.mem a (s 1) ∧ V.atPair (s 2) a (s 0) ∧ V.atPair (s 2) a (s 3) ∧ V.atPair (s 2) a (s 4))
    (by int16410)
  obtain ⟨_,m,_,_,e,f⟩ := h _ _ u v ⟨D,l.subset i (fun _ b => ((d _).mp b).1),p,q,rfl,d⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact ⟨_,m,f⟩

theorem fork_dense (o : OrderOn V P L) (k : Fork V P L p q D₀) : DenseOn V P L D₀ := by
  refine ⟨fun _ h => ((k _).mp h).1,?_⟩
  intro z hz
  by_cases m : ∃ u, V.mem u P ∧ V.atPair L u z ∧ V.atPair L u p ∧ V.atPair L u q
  · obtain ⟨u,b,h,w⟩ := m
    exact ⟨_,(k _).mpr ⟨b,.inl w⟩,h⟩
  exact ⟨_,(k _).mpr ⟨hz,.inr m⟩,o.refl _ hz⟩

def ClosedPrefixes (V : ZFCModel.{0}) (A : V.obj) :=
  ∀ p x q, V.mem p A → V.mem x A → Bank13B2.Prefix V p x q → V.mem q A

theorem prefixes (l : Universe V k χ H) : Enough V H (ClosedPrefixes V) := by
  obtain ⟨T,t⟩ := V.cartesian H H
  obtain ⟨_,r⟩ := V.relate T H (V.env H)
    (fun s => ∃ p x, s 0 = V.ordered p x ∧ Bank13B2.Prefix V p x (s 1))
    (by unfold Bank13B2.Prefix; int16410)
  apply (Fragment.collect t r).apply
  intro A s h p x q u v f
  obtain ⟨_,m,_,_,e,g⟩ := h _ _ u v
    ⟨q,l.subset (s _ u) (fun _ b => ((f _).mp b).1),p,x,rfl,f⟩
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  exact Construction.eq_pre g f ▸ m
end Reading

end IU13B2.Dyadic.InternalTree
