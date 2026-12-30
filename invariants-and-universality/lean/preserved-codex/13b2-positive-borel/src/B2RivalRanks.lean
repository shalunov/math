import B2RivalRows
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

variable {C EL ER ML MR Fl Fr Bdy o : V.obj}

local macro "row_tickets" : tactic => `(tactic| repeat first | apply relativeTicket.map | apply relativeTicket.sub | apply relativeTicket.both | apply relativeTicket.inside | apply relativeTicket.hit | apply relativeTicket.iff | apply relativeTicket.either | apply relativeTicket.eq | apply relativeTicket.mem | apply relativeTicket.atPair | apply relativeTicket.pair | apply relativeTicket.succ | apply relativeTicket.each | apply relativeTicket.some | apply relativeTicket.neg | apply relativeTicket.imp)


/-- The only unbounded test in the rank recursion ranges over the
    entire domain of the current upper ticket. -/
def rowLevels (V : ZFCModel.{0}) (U b Y H : V.obj) :=
  V.Map H b Y ∧ ∀ i, V.mem i b → ∀ x, V.mem x Y → V.atPair H i x →
    ∀ t, V.mem t U → (V.mem t x ↔ ∃ j, V.mem j i ∧ ∃ y, V.mem y Y ∧ V.atPair H j y ∧ V.sub t y)

theorem rowLevels.ticket (V : ZFCModel.{0}) (b Y H : Nat) :
    relativeTicket V (fun u s => rowLevels V u (s b) (s Y) (s H)) := by
  unfold rowLevels
  row_tickets

theorem rowLevels.read (hu : levels V γ L)
    (o : V.Ordinal γ) (y : V.mem Y (V.app L γ)) (ob : V.Ordinal b)
    (r : rowLevels V (V.app L γ) (V.succ b) Y H) : levels V b H := by
  refine ⟨⟨Y,r.1⟩,?_⟩
  have k := hu.trans o (at_top _ _) _ y
  intro i v x
  have ih := r.1.2 _ v
  have t := r.2 _ v _ ih.1 ih.2 x
  constructor
  · intro n
    obtain ⟨j,jv,u,_,p,s⟩ := (t (hu.trans o (at_top _ _) _ (k _ ih.1) _ n)).mp n
    exact ⟨j,jv,by rwa [map_at r.1 p]⟩
  rintro ⟨j,jv,p⟩
  have jh := r.1.2 _ ((ordinal_succ_native ob).1 _ v _ jv)
  exact (t (rank_subset_mem hu (k _ jh.1) p)).mpr ⟨j,jv,_,jh.1,jh.2,p⟩

theorem rowLevels.make (U : V.obj) (o : V.Ordinal b) (l : levels V b H)
    (m : V.Map H (V.succ b) Y) :
    rowLevels V U (V.succ b) Y H := by
  refine ⟨m,?_⟩
  intro i v x _ t a _
  obtain rfl := map_at m t
  rw [l.2 _ v]
  constructor
  · rintro ⟨j,jv,s⟩
    have p := m.2 _ ((ordinal_succ_native o).1 _ v _ jv)
    exact ⟨j,jv,_,p.1,p.2,s⟩
  rintro ⟨j,jv,_,_,e,s⟩
  exact ⟨j,jv,by rwa [map_at m e]⟩


end IU13B2.Dyadic.InternalTree.Loom
