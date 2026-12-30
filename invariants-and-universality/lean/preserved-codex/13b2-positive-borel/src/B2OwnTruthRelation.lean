import B2OwnTruthRead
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


variable {S₀ : returnData V} {U' g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


def ownedRelation (V : ZFCModel.{0}) (A : V.obj) (S : returnData V) (n X T U p F R : V.obj) :=
  ∀ Y Y', V.atPair R Y Y' ↔ V.atPair F Y Y' ∧ ownedHolds V A S n X T U p Y Y'

include q₀ in
theorem ownedQuotient.relation (nw : V.mem n V.omega) (u : codes V n X U)
    (v : codes V n T U') (r : foldLeast V n X T U U' F) :
    ∃ R, ownedRelation V A S₀ n X T U p F R := by
  obtain ⟨R,w⟩ := V.relate (V.power U) (V.power U')
    (push A (push n (push X (push T (push U (push S₀.I (push S₀.K (push S₀.f (push p (V.env F))))))))))
    (fun s => V.atPair (s 11) (s 0) (s 1) ∧
      ownedSyntax V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 0) (s 1))
    (by unfold ownedSyntax; sets16410)
  change V.Rel (V.power U) (V.power U') R (fun Y Y' => V.atPair F Y Y' ∧
    ownedSyntax V A n X T U S₀.I S₀.K S₀.f p Y Y') at w
  refine ⟨R,fun Y Y' => ⟨?_,?_⟩⟩
  · intro h
    obtain ⟨_,_,a,b,c⟩ := w.1 _ h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) c
    obtain ⟨e,t⟩ := (w.2 _ _ a b).mp h
    exact ⟨e,(q₀.syntaxIff nw u v ((r _ _).mp e).2.2).mp t⟩
  rintro ⟨h,d⟩
  obtain ⟨a,b,c⟩ := (r _ _).mp h
  exact (w.2 _ _ ((V.laws.power_spec _ _).mpr a) ((V.laws.power_spec _ _).mpr b)).mpr
    ⟨h,(q₀.syntaxIff nw u v c).mpr d⟩

end IU13B2.Dyadic.InternalTree.Loom
