import TreeSame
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

open Fragment

/-- Fragment for search codes. The two graph schemas are Separation on
an arbitrary bound and on its square. They have no existence-of-branch or
satisfaction premises. -/
structure Operations (V : ZFCModel.{0}) (U : V.obj)  : Prop extends Basis V U where
  columns : Columns V U
  product : ∀ {a b}, V.mem a U → V.mem b U → ∃ z, V.mem z U ∧ V.Product a b z
  finiteSets : ∀ {a}, V.mem a U → Count V a → ∃ z, V.mem z U ∧ Family V a z
  select : ∀ {b x s a f d}, V.mem b U → V.mem x U → V.mem s U → V.mem a U →
    V.mem f U → V.mem d U → ∃ t, V.mem t U ∧ ∀ z, V.mem z t ↔
      V.mem z b ∧ Node V V.omega x s a f d z
  edges : ∀ {t}, V.mem t U → ∃ e, V.mem e U ∧ V.Rel t t e (Step V)

theorem regular_ops (h : Universe V k χ H) (ω : V.mem V.omega H) : Operations V H := by
  have m := stage h ω
  refine ⟨m,columns h ω,?_,?_,?_,?_⟩
  · intro a b r s
    obtain ⟨_,p⟩ := V.cartesian a b
    exact ⟨_,small_product h r s p,p⟩
  · intro a r c
    obtain ⟨z,p⟩ := family_exists V a
    have w := StemCode.finite_subsets c (T := z) (fun _ e => (p _).mp e)
    refine ⟨_,closed_small h ?_ (ZFCModel.trans w (small_mem h ω)),p⟩
    intro b e
    obtain ⟨l,n⟩ := (p _).mp e
    exact m.finite (fun i z => h.transitive _ r _ (l i z)) n
  · intro b x s a f d r _ _ _ _ _
    obtain ⟨t,g⟩ := V.cut b (push V.omega (push x (push s (push a (push f (V.env d))))))
      (fun e => Node V (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 0)) (dNode V 1 2 3 4 5 6 0)
    exact ⟨_,h.subset r (fun _ u => ((g _).mp u).1),g⟩
  intro t e
  obtain ⟨_,p⟩ := V.cartesian t t
  obtain ⟨_,r⟩ := V.relate t t (V.env t) (fun s => Step V (s 0) (s 1)) (dStep V 0 1)
  exact ⟨_,h.subset (small_product h e e p) (fun _ u => (p _).mpr (r.1 _ u)),r⟩

theorem regular_stems (h : Universe V k χ H) (ω : V.mem V.omega H)
    (v : StemCode.ValidStems W S) : V.mem S H :=
  closed_small h (fun _ e => (stage h ω).stem v e)
    (ZFCModel.trans (stems_count v) (small_mem h ω))

end IU13B2.Dyadic.InternalTree
