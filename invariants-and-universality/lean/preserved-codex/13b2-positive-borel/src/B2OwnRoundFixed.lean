import B2OwnRoundShared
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

variable {κ' ℓ' θ' R' Y' Z' F' σ A' : V.obj}

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}



/-- No external induction on the ordinal of the internal cut is used. -/
theorem rowLevels.fixedCommon (h : rowLevels V T (V.succ η) Y H)
    (a : V.isTrans T) (tz : V.mem Y T) (o : V.Ordinal η)
    (e : Elementary V T X f) (b : V.isTrans X)
    (down : ∀ i, V.mem i (V.succ η) → V.sub (V.app f (V.app H i)) (V.app H i)) :
    ∀ i, V.mem i (V.succ η) → ∀ x, V.mem x (V.app H i) → V.app f x = x := by
  obtain ⟨F,z⟩ := V.cut (V.succ η) (push H (V.env f))
    (fun s => ∃ A x y, V.atPair (s 1) (s 0) A ∧ V.mem x A ∧ V.atPair (s 2) x y ∧ y ≠ x)
    (by sets16410)
  change ∀ i, V.mem i F ↔ V.mem i (V.succ η) ∧
    ∃ A x y, V.atPair H i A ∧ V.mem x A ∧ V.atPair f x y ∧ y ≠ x at z
  intro i im x xi
  have xt := a _ (a _ tz _ (h.1.2 _ im).1) _ xi
  by_contra bad
  obtain ⟨k,kf,least⟩ := V.laws.foundation F (nonempty_set ((z _).mpr
    ⟨im,_,_,_,(h.1.2 _ im).2,xi,(e.1.2 _ xt).2,bad⟩))
  obtain ⟨km,C,u,v,hc,uc,uv,no⟩ := (z _).mp kf
  have ut := a _ (a _ tz _ (pair_domain h.1 hc).2) _ uc
  obtain ⟨j,jk,m,mt,hm,sm⟩ := (h.2 _ km _ (pair_domain h.1 hc).2 hc _ ut).mp uc
  have jm := (ordinal_succ_native o).1 _ km _ jk
  have m₀ := a _ tz _ mt
  have fixed : ∀ x, V.mem x m → V.app f x = x := by
    intro y ym
    by_contra moved
    exact least _ jk ((z _).mpr ⟨jm,_,_,_,hm,ym,(e.1.2 _ (a _ m₀ _ ym)).2,moved⟩)
  apply no
  rw [←map_at e.1 uv]
  apply V.laws.ext
  intro y
  constructor
  · intro yu
    have low : V.sub (V.app f m) m := by rw [←map_at h.1 hm]; exact down _ jm
    have sub : V.sub (V.app f u) (V.app f m) :=
      ((innerEmbedding.ofFull e a b).read (relativeTicket.sub V 0 1)
        (push u (V.env m)) (by rintro (_|_); exact ut; exact m₀)).mp sm
    have ym := low _ (sub _ yu)
    exact (e.mem_iff (a _ m₀ _ ym) ut).mp (by rwa [fixed _ ym])
  intro yu
  have u' := (e.mem_iff (a _ ut _ yu) ut).mpr yu
  rwa [fixed _ (sm _ yu)] at u'

end IU13B2.Dyadic.InternalTree.Loom
