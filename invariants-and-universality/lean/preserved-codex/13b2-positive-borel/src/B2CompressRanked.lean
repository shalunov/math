import B2CompressOrder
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



/-- The relation is oriented from the smaller value to the larger one.
    The recursion includes every representative, prior to quotienting. -/
structure rankedRoster (V : ZFCModel.{0}) (A I K E F W R α r T p : V.obj) : Prop where
  reps : subtreeRoster V A I K E W
  edges : V.Rel W W R (fun x y => ShortExtenderRead V F x y false)
  ordinal : V.Ordinal α
  rank : V.Map r W α
  ontoRank : V.Onto r W α
  strict : ∀ x y, V.mem x W → V.mem y W → V.atPair R x y → V.mem (V.app r x) (V.app r y)
  founded : InternallyWellFounded V W R
  collapse : CollapseCode V W R W T p
  onto : V.Onto p W T

theorem subtreeQuotient.ranked (h : Inaccessible V η) (v : levels V η H)
    (k₀ : V.mem K (V.app H η)) (u : subtreeQuotient V (V.app H η) T f I K E F L q)
    (A : V.obj) : ∃ W R α r B p, rankedRoster V A I K E F W R α r B p := by
  obtain ⟨W,s'⟩ := subtreeRoster.build V A I K E
  obtain ⟨Z,d⟩ := subtreeDown.build V F W
  obtain ⟨_,_,rk⟩ := u.arbitraryRank h v k₀ s' d
  have nb := (ranking V W Z).mpr ⟨_,_,rk⟩
  obtain ⟨R,e⟩ := V.relate W W (V.env Z)
    (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel W W R (fun x y => V.atPair Z y x) at e
  have wf : InternallyWellFounded V W R := by
    intro B s₀ z
    obtain ⟨x,m,l⟩ := InternalTree.minimum nb s₀ z
    exact ⟨_,m,fun _ a t => l _ a ((e.2 _ _ (s₀ _ a) (s₀ _ m)).mp t)⟩
  obtain ⟨B,p,m,n⟩ := actual_internal_collapse_total wf
  obtain ⟨θ,g,o,k,l⟩ := ranked_attempt_tree (M:=V) (R:=W) (μ:=R) (by
    rintro ⟨b,c,w⟩
    exact nb ⟨b,c,fun _ a => (e.2 _ _ (c.2 _ (V.laws.infinity.1.2 _ a)).1
      (c.2 _ a).1).mp (w _ a)⟩)
  obtain ⟨α,r,j,t,a,z⟩ := fixedCompress o k
  exact ⟨_,_,_,_,_,_,s',⟨e.1,fun x y i j' =>
    (e.2 _ _ i j').trans (d.2 _ _ j' i)⟩,j,t,a,
    fun _ _ i w y => z _ _ i w (l _ _ i w y),wf,m,n⟩


end IU13B2.Dyadic.InternalTree.Loom
