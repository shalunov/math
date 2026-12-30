import B2ReadIssuerHop
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {N₀ : ZFCModel.{0}} {ι : Inclusion V N₀} {s₀ : N₀.obj}
variable {m z a₀ b₀ u₀ v₀ w₀ f₀ t₀ r₀ : V.obj}
open SyntaxAll
variable {f₁ f₂ g₁ g₂ n₁ n₂ a₁ a₂ b₁ b₂ m₁ m₂ p₁ p₂ : V.obj}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height
variable {t₁ t₂ t₃ b₃ a₃ h₀ h₁ h₂ h₃ z₀ z₁ z₂ z₃ e₁ e₂ i₁ i₂ : V.obj}
open IU13B1.NativeProjection
variable {p₀' p₁' w₁ w₂ : V.obj}

variable {W₁ W₂ : ZFCModel.{0}} {η : Inclusion N₀ W₁}
variable {𝒥 : V.obj → Prop}
variable {p₀ : V.obj}
variable {w w' p q r₁ r₂ θ ζ₀ ζ₁ ζ₂ ω ℓ h₄ : V.obj}
variable {𝒥₀ : V.obj → Prop} {C₀ O₀ S₀ E₀ W₀ G₀ q₀ g₀ a₄ a₅ a₆ : V.obj}

variable {h k₀ t₄ η₁ η₂ t₅ G₁ : V.obj} {u' v' α' y' : N₀.obj}

variable {ℐ : V.obj → Prop} {Z₂ Z₃ Λ Γ : V.obj}

open RankSets
variable {π₀ Q₀ Y₀' T₀ : N₀.obj}

variable {V₀ E₁ E₂ o c' : V.obj}

variable {a' : actualAlphabet V δ}

variable {P' I' : a'.ext.obj}

open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {O' C' S' : V.obj}

variable {G' Q' U' n' i' u'' v'' : a'.ext.obj}

structure letterTrace (V : ZFCModel.{0}) (G Q U z M : V.obj) : Prop where
  path : V.Map M V.omega U
  begins : V.app M V.empty = z
  next : ∀ n, V.mem n V.omega → nextTest V G Q (V.app M n) (V.app M (V.succ n))

theorem letterTrace.exists (p : V.mem z U)
    (h : ∀ u, V.mem u U → ∃ v, V.mem v U ∧ nextTest V G Q u v) :
    ∃ M, letterTrace V G Q U z M := by
  obtain ⟨J,r⟩ := nextTest.internal V U G Q
  obtain ⟨g',m,l⟩ := select r h
  obtain ⟨M,f',run⟩ := V.iterate m p
  refine ⟨M,f',map_at f' run.1,?_⟩
  intro n w
  have v := f'.2 n w
  rw [map_at f' (run.2 _ _ _ _ v.2 (m.2 _ v.1).2 rfl)]
  exact l _ v.1

theorem letterTrace.time (t : letterTrace V G Q U (clockCell V V.empty i A x) L)
    (w : V.mem n V.omega) (e : V.app L n = clockCell V m z B y) : n = m := by
  have bound : ∀ n, V.mem n V.omega →
      ∀ q m i A x, V.atPair L n q → clockAt V m i A x q → n = m := by
    refine V.induct (V.env L) (fun s => ∀ q m i A x, V.atPair (s 1) (s 0) q →
      clockAt V m i A x q → s 0 = m)
      (by
        unfold clockAt
        sets16410) ?_ ?_
    · intro q m i A x g' h
      exact (clockCell.unique (t.begins.symm.trans ((map_at t.path g').trans (clockAt.eq.mp h)))).1
    intro n u ih q m i A x g' h
    obtain ⟨b,_,_,_,a,_,_,_,_,_,_,_,_,_,_,_,_,c,r,v,_⟩ := t.next _ u
    have eq := ih _ _ _ _ _ (t.path.2 _ u).2 c
    have d' := (clockCell.unique ((clockAt.eq.mp r).symm.trans
      ((map_at t.path g').trans (clockAt.eq.mp h)))).1
    exact (congrArg V.succ eq).trans (v.symm.trans d')
  exact bound _ w _ _ _ _ _ (t.path.2 _ w).2 (clockAt.eq.mpr e)


end IU13B2.Dyadic.InternalTree.Loom
