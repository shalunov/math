import B2TwoFragmentCodes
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

/-- Both tables are ordinary sets in the same ground. S bounds the
    words, D the records, and Λ the possible realization ordinals. -/
structure fragmentTables (G : SharpEMDecoder V) (δ W B A X τ S D Λ K L : V.obj) : Prop where
  upper : ∀ f m α, V.atPair K (V.ordered f m) α ↔ V.mem f S ∧ V.mem m D ∧ V.mem α Λ ∧
    upperCode V V.omega V.empty δ W G.C B A X τ (V.ordered f m) α
  reply : ∀ f m β, V.atPair L (V.ordered f m) β ↔ V.mem f S ∧ V.mem m D ∧ V.mem β Λ ∧
    replyCode V V.omega V.empty δ W G.C B A X τ (V.ordered f m) β

theorem pairedRel {P₀ : V.obj → V.obj → Prop}
    (h : V.Product B D U) (q : V.Rel U Λ R P₀) :
    ∀ f m α, V.atPair R (V.ordered f m) α ↔ V.mem f B ∧ V.mem m D ∧
      V.mem α Λ ∧ P₀ (V.ordered f m) α := by
  intro f m α
  constructor
  · intro r
    obtain ⟨_,_,a,b,e⟩ := q.1 _ r
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    obtain ⟨l,k⟩ := (product_entry h _ _).mp a
    exact ⟨l,k,b,(q.2 _ _ a b).mp r⟩
  exact fun g => (q.2 _ _ ((product_entry h _ _).mpr ⟨g.1,g.2.1⟩) g.2.2.1).mpr g.2.2.2

theorem fragmentTables.make (G : SharpEMDecoder V) (δ W B A X τ S D Λ : V.obj) :
    ∃ K L, fragmentTables G δ W B A X τ S D Λ K L := by
  obtain ⟨U,p⟩ := V.cartesian S D
  let e := push V.omega (push V.empty (push δ (push W (push G.C (push B
    (push A (push X (V.env τ))))))))
  obtain ⟨K,r⟩ := V.relate U Λ e (fun s =>
    upperCode V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 0) (s 1))
    (upperCode.code V 5 6 7 8 9 10 11 12 13 0 1)
  obtain ⟨L,l⟩ := V.relate U Λ e (fun s =>
    replyCode V (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 9) (s 10) (s 0) (s 1))
    (replyCode.code V 5 6 7 8 9 10 11 12 13 0 1)
  exact ⟨K,L,pairedRel p r,pairedRel p l⟩


end IU13B2.Dyadic.InternalTree.Loom
