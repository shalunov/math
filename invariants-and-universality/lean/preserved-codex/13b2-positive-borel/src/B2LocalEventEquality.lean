import B2LocalEventDiagonal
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


variable {S₀ : returnData V} {g₀ g₁ g₂ h₀ h₁ h₂ C C' D₁ D₂ a' b' c' : V.obj}
variable (q₀ : ownedQuotient V Z X j δ H A η k w T L p S₀)


include q₀ in
theorem ownedQuotient.singleton (i : ownedIndex V A S₀ a D)
    (x : V.mem f X) (m : V.Map f D X) :
    ∃ b, V.mem b X ∧ V.Map b D X ∧ ∀ t, V.mem t D → V.app b t = V.pair (V.app f t) (V.app f t) := by
  have l : requestFormula V (fun _ f _ _ _ t z => ∃ y, V.atPair f t y ∧ z = V.pair y y) :=
    ⟨by int16410,fun _ _ _ _ _ _ => relativeTicket.output _ _ (relativeTicket.double _ _ _ _)⟩
  obtain ⟨b,y,g,h⟩ := q₀.path.obtainRow q₀.lists q₀.low q₀.domain q₀.level i.dom l x x x x
    (fun t w => by
      have v := (m.2 _ w).1
      have s := q₀.chart.insert.pairs q₀.path.target q₀.chart.omega _ _ v v
      exact ⟨_,q₀.path.target _ s _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl)),_,(m.2 _ w).2,rfl⟩)
  refine ⟨_,y,g,fun t d => ?_⟩
  obtain ⟨_,p,v⟩ := h _ d
  rwa [map_at m p]

include q₀ in
theorem ownedQuotient.eqSet (i : ownedIndex V A S₀ a D)
    (x₀ : V.mem g₀ X) (x₁ : V.mem g₁ X) (m : V.Map g₀ D X) (n : V.Map g₁ D X)
    (v : V.mem R A) (s : V.sub R D) (u : V.mem a (V.app S₀.f R))
    (l : ∀ t, V.mem t R → V.app g₀ t = V.app g₁ t) :
    fiberValue V p g₀ a = fiberValue V p g₁ a := by
  apply V.laws.ext
  intro z
  have eq (w : V.mem z T) :
      V.mem z (fiberValue V p g₀ a) ↔ V.mem z (fiberValue V p g₁ a) := by
    obtain ⟨_,_,_,j',y,t,rfl⟩ := q₀.pull w
    obtain ⟨B,b,k,d⟩ := q₀.event j' i y x₀ t m
    obtain ⟨C,c,f,g⟩ := q₀.event j' i y x₁ t n
    have rule : relativeTicket V (fun _ r => ∀ x, V.mem x (r 0) → ∀ y, V.mem y (r 1) →
        (V.atPair (r 2) x y ↔ V.atPair (r 3) x y)) :=
      relativeTicket.inside _ (relativeTicket.inside _ ((relativeTicket.atPair _ _ _ _).iff
        (relativeTicket.atPair _ _ _ _)))
    have e := q₀.inner.read rule (push _ (push R (push B (V.env C)))) (by
      rintro (_|_|_|r); exact j'.dom; exact v; exact b; exact c)
    exact k.trans ((e.mp (fun x t y h => by
      exact (d _ _ t (s _ h)).trans (by rw [l _ h]; exact (g _ _ t (s _ h)).symm)) _ j'.hit _ u).trans f.symm)
  exact ⟨fun u => (eq (q₀.target _ (q₀.value i x₀ m) _ u)).mp u,
    fun u => (eq (q₀.target _ (q₀.value i x₁ n) _ u)).mpr u⟩

end IU13B2.Dyadic.InternalTree.Loom
