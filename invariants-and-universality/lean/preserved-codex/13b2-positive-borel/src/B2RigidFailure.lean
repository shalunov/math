import B2UnsafeRetained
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


open IU13B1.Large
variable {δ i j m n d e χ κ z r w t₀ I J E : V.obj}
variable {𝓙 : V.obj → Prop} {N₀ : ZFCModel.{0}}
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Rank.Height IU13B1.NativeProjection
variable {p q r₁ r₂ : V.obj}
variable {j' i' L' E' D' Q' T' U' W' w' H' : V.obj}
open RankSets IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
variable {ℓ θ u₀ v₀ Z₀ : V.obj}

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ B₀ : V.obj}
variable {ι : Inclusion V N₀} {x' y' n' f' : N₀.obj}
variable {Λ μ ν η Φ Ψ Γ Ω : V.obj}
variable {Δ J₀ K₀ : V.obj}
variable {xx yy PP II JJ RR KK LL ii nn ww kk bb : a₀.ext.obj}
variable {ee oo uu aa : a₀.ext.obj}
variable {rules states : a₀.ext.obj}

variable {π₀ Q₀ s₀ p₁ Y₁ c₁ r₀ : N₀.obj} {Z₁ Z₂ : V.obj}

/-- If the retained chart has not moved the critical segment, a
    commuting factor is impossible at a genuine jumping edge. -/
theorem localMove.rigid_failure (a : localMove V δ W H κ ℓ θ R Y j A)
    (h : V.mem κ A)
    (v : ∀ x, V.mem x (V.succ κ) → N₀.app s₀ (ι.j x) = ι.j x) :
    noSquare ι A a.T a.f Q₀ s₀ := by
  rintro ⟨p,e,k⟩
  obtain ⟨fixed,_,jump,_⟩ := a.jumps h
  have t := (a.step.1.2 _ h).1
  have w := a.after _ t _ jump
  have u := (ι.mem _ _).mpr w
  have p₁ := (e.mem_iff u ((ι.mem _ _).mpr t)).mpr ((ι.mem _ _).mpr jump)
  rw [k _ h,v _ (at_top _ _)] at p₁
  obtain ⟨x,b,q⟩ := (ι.members _ _).mp p₁
  have ax := a.before _ h _ b
  have z := k _ ax
  rw [fixed _ b,v _ (below_top b)] at z
  have q₁ := e.2.1 _ _ ((ι.mem _ _).mpr (a.after _ w _ b)) u (z.trans q)
  exact not_self ((ι.inj _ _ q₁) ▸ b)

theorem localMove.rigid_gate (a : localMove V δ W H κ ℓ θ R Y j A)
    (h : V.mem κ A) (c₀ : Elementary N₀ (ι.j A) Q₀ s₀)
    (cover : seesInterval ι A (V.succ κ) s₀) :
    ¬ NominalOldStep ι A a.T a.f Q₀ s₀ := by
  have fixed := cover.fixed c₀ a.before (ordinal_succ_native (ord_mem a.issuer.h.1.1 a.issuer.kδ))
  exact (a.rigid_failure (Q₀ := Q₀) h fixed).no_reading a.before a.after a.step.1 c₀.1

end IU13B2.Dyadic.InternalTree.Loom
