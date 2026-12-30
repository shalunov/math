import B2ReadWindow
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

/-- Only a prefix of y is used in an offer. The response column has
    an extra clock index and refers to the reply played at that index. -/
structure visibleColumns (V : ZFCModel.{0}) (ξ y S D Λ K L F I J U T : V.obj) : Prop where
  up : ∀ f m α, V.atPair U (V.ordered f m) α ↔
    V.mem f S ∧ V.mem m D ∧ V.mem α Λ ∧ V.atPair K (V.ordered f m) α ∧ tagWindow V ξ y f m
  down : ∀ f n β, V.atPair T (V.ordered f n) β ↔ V.mem f S ∧ V.mem n V.omega ∧
    V.mem β Λ ∧ tagWindow V ξ y f (V.app F (V.app I n)) ∧ V.atPair L (V.ordered f (V.app J n)) β

theorem visibleColumns.make (ξ y S Λ K L : V.obj) (a : V.Map F V.omega D)
    (b : V.Map I V.omega V.omega) (c : V.Map J V.omega D) :
    ∃ U T, visibleColumns V ξ y S D Λ K L F I J U T := by
  obtain ⟨R,q⟩ := V.cartesian S D
  obtain ⟨P,t⟩ := V.cartesian S V.omega
  obtain ⟨U,u⟩ := V.relate R Λ (push ξ (push y (V.env K)))
    (fun s => V.atPair (s 4) (s 0) (s 1) ∧
      ∃ f m, s 0 = V.ordered f m ∧ tagWindow V (s 2) (s 3) f m)
    (by repeat first | apply tagWindow.code | apply ZFCModel.D.both | apply ZFCModel.D.some |
      apply ZFCModel.D.orderedEq | apply ZFCModel.D.atPair)
  obtain ⟨T,h⟩ := V.relate P Λ (push ξ (push y (push L (push F (push I (V.env J))))))
    (fun s => ∃ f n i m r w, s 0 = V.ordered f n ∧ V.atPair (s 6) n i ∧
      V.atPair (s 5) i m ∧ V.atPair (s 7) n r ∧ w = V.ordered f r ∧
      V.atPair (s 4) w (s 1) ∧ tagWindow V (s 2) (s 3) f m)
    (by iterate 6 apply ZFCModel.D.some
        iterate 6
          apply ZFCModel.D.both
          · sets16410
        apply tagWindow.code)
  refine ⟨U,T,?_,?_⟩
  · intro f m α
    rw [pairedRel q u]
    constructor
    · rintro ⟨x,d,k,l,_,_,e,z⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj e
      exact ⟨x,d,k,l,z⟩
    exact fun ⟨x,d,k,l,z⟩ => ⟨x,d,k,l,f,m,rfl,z⟩
  intro f n β
  rw [pairedRel t h]
  constructor
  · rintro ⟨x,d,k,_,_,i,m,r,_,e,j,p,g,rfl,l,z⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    rw [map_at b j,map_at a p,map_at c g]
    exact ⟨x,d,k,z,l⟩
  rintro ⟨x,d,k,z,l⟩
  exact ⟨x,d,k,f,n,_,_,_,_,rfl,(b.2 _ d).2,(a.2 _ (b.2 _ d).1).2,(c.2 _ d).2,rfl,l,z⟩


end IU13B2.Dyadic.InternalTree.Loom
