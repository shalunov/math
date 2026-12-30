import B2OwnWordRead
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


def jointState (V : ZFCModel.{0}) (w o U C S x y z Z a b : V.obj) :=
  V.Map a w U ∧ V.Map b w U ∧
    (∀ c, V.mem c C → (V.atPair S c a ↔ V.atPair S c b)) ∧
    V.atPair a o x ∧ V.atPair b o y ∧
    ∀ t i j, V.atPair z t i → V.atPair Z t j →
      ∃ k, V.mem k w ∧ V.atPair a k i ∧ V.atPair b k j

theorem jointState.form (V : ZFCModel.{0}) (w o U C S x y z Z a b : Nat) :
    V.D (fun s => jointState V (s w) (s o) (s U) (s C) (s S) (s x) (s y) (s z) (s Z) (s a) (s b)) := by
  unfold jointState
  sets16410

theorem guardShift (G : SharpEMDecoder V) (q : sharpEMTicketFrame V B X G.C E T)
    (r : V.isTrans X) (iw : V.mem i V.omega) (jw : V.mem j V.omega)
    (cw : V.mem c G.C) :
    ∃ p, V.mem p G.C ∧ ∀ a, V.Map a V.omega X → ∀ b, V.Map b V.omega X →
      ∀ y, V.mem y X → sharpAssignmentPush V a b y →
      ∀ f, V.mem f X → shiftGraph V (V.app a i) (V.app a j) y f →
        V.Ordinal (V.app a j) → (V.atPair T p a ↔ V.atPair T c b) := by
  have ticket : relativeTicket V (fun W s => ∃ f, V.mem f W ∧
      shiftGraph V (s 1) (s 2) (s 0) f) := by
    apply relativeTicket.some
    apply shiftGraph.ticket
  obtain ⟨φ,l⟩ := ticket
  let t := push V.empty (push (V.succ i) (fun _ => V.succ j))
  have nat (k) : V.mem (t k) V.omega := by
    rcases k with _|_|k
    · exact V.laws.infinity.1.1
    · exact V.laws.infinity.1.2 _ iw
    exact V.laws.infinity.1.2 _ jw
  obtain ⟨p,w,k⟩ := sharp_actual_em_formula_guard G cw φ t nat
  refine ⟨p,w,?_⟩
  intro a m b n y v u f e h o
  have law (y b) (n : V.Map b V.omega X) (u : sharpAssignmentPush V a b y) :
      sharpClassSat V.mem (fun z => V.mem z X) (fun j => V.app b (t j)) φ ↔
        ∃ f, V.mem f X ∧ shiftGraph V (V.app a i) (V.app a j) y f := by
    refine (l X r _ (fun i => (n.2 _ (nat i)).1)).trans ?_
    change (∃ f, V.mem f X ∧ shiftGraph V (V.app b (V.succ i))
      (V.app b (V.succ j)) (V.app b V.empty) f) ↔ _
    rw [map_at n u.1,map_at n (u.2 _ _ _ iw rfl (m.2 _ iw).2),
      map_at n (u.2 _ _ _ jw rfl (m.2 _ jw).2)]
  rw [k _ _ _ _ _ _ q m]
  constructor
  · intro yes
    obtain ⟨d,dm,dp,t⟩ := yes _ v _ n u ((law _ _ n u).mpr ⟨f,e,h⟩)
    rwa [sharp_assignment_push_unique m dm n dp u] at t
  intro a' x _ g l' r' t
  obtain ⟨_,_,s⟩ := (law _ _ l' r').mp t
  obtain rfl := h.unique s o
  exact ⟨_,n,u,a'⟩

end IU13B2.Dyadic.InternalTree.Loom
