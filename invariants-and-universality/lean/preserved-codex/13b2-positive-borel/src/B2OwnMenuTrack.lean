import B2OwnMenuLegal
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


variable {D₀ D₁ S₁ S₂ : V.obj}
variable {MM : a₀.ext.obj}

structure menuTrack (a : actualAlphabet V δ) (S₁ S₂ d Q : V.obj)
    (x y R P I J M₁ : a.ext.obj) : Prop where
  indices : a.ext.Map I a.ext.omega a.ext.omega
  letters : a.ext.Map M₁ a.ext.omega (a.emb.j (V.app a.H δ))
  replies : a.ext.Map J a.ext.omega (a.emb.j (V.app a.H δ))
  chosen : ∀ k, a.ext.mem k a.ext.omega → a.ext.app M₁ k = a.ext.app a.F (a.ext.app I k)
  least : ∀ k, a.ext.mem k a.ext.omega → LeastLegal a.ext R a.F (a.ext.app P k) (a.ext.app I k)
  reply : ∀ k, a.ext.mem k a.ext.omega → a.ext.atPair (a.emb.j Q) (a.ext.app M₁ k) (a.ext.app J k)
  rule : ∀ k m, a.ext.mem k a.ext.omega → a.ext.mem m (a.emb.j (V.app a.H δ)) →
    (a.ext.atPair R (a.ext.app P k) m ↔ legalLetter a.ext (a.emb.j δ) a.ext.empty
      (a.emb.j S₁) (a.emb.j S₂) x y M₁ J k m ∧
      ∀ i, a.ext.mem i a.ext.omega → k = a.ext.succ i →
        a.ext.mem (a.ext.app (a.emb.j d) (a.ext.app M₁ i)) (a.ext.app (a.emb.j d) m))

theorem menuTrack.atIndex (t : menuTrack a₀ S₁ S₂ d Q xx yy RR PP II JJ MM)
    (w : a₀.ext.mem nn a₀.ext.omega) :
    legalLetter a₀.ext (a₀.emb.j δ) a₀.ext.empty (a₀.emb.j S₁) (a₀.emb.j S₂)
      xx yy MM JJ nn (a₀.ext.app MM nn) ∧
    ∀ i, a₀.ext.mem i a₀.ext.omega → nn = a₀.ext.succ i →
      a₀.ext.mem (a₀.ext.app (a₀.emb.j d) (a₀.ext.app MM i))
        (a₀.ext.app (a₀.emb.j d) (a₀.ext.app MM nn)) := by
  obtain ⟨_,m,p⟩ := (t.least _ w).1
  apply (t.rule _ _ w (t.letters.2 _ w).1).mp
  rwa [t.chosen _ w,map_at a₀.table.1 m]

theorem menuTrack.ledger (t : menuTrack a₀ S₁ S₂ d Q xx yy RR PP II JJ MM)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d) :
    responseLedger a₀ d Q RR PP II JJ := by
  have r := lift_map a₀.emb d₀.1
  refine ⟨choiceRun.from_steps t.indices a₀.table.1 r t.least ?_ ?_,t.replies,?_,?_⟩
  · intro n u
    obtain ⟨k,a,e⟩ := (a₀.emb.members _ _).mp (r.2 _ (a₀.table.1.2 _ (t.indices.2 _ u).1).1).1
    rw [← e]
    exact Rise.trans_image a₀.emb (ord_mem l.1.1.1 a).1
  · intro i w
    have s := a₀.ext.laws.infinity.1.2 _ w
    rw [←t.chosen _ w,←t.chosen _ s]
    exact (t.atIndex s).2 _ w rfl
  · intro i w
    rw [←t.chosen _ w]
    exact t.reply _ w
  intro n κ p l v N w tag
  rw [←t.chosen _ w] at tag
  exact (t.atIndex w).1.timed w tag

end IU13B2.Dyadic.InternalTree.Loom
