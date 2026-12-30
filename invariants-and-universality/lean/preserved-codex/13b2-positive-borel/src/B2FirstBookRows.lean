import B2FirstArenaBook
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

variable (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)

include h in
theorem firstBook.rows (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (t : entryBack a₀.emb ξ X xx yy ii ww n u v f) :
    playBase G δ (V.ordered X f) τ W A₀ ∧
    ∃ β P, shiftBank a₀ f β L P ∧ ∀ κ, V.mem κ δ →
      ∃ μ N, V.mem κ μ ∧ highRow G a₀ d X f τ W A₀ j i L β μ N := by
  have p := h.arena
  have y : rowLimit V τ W :=
    ⟨p.rank,p.lower,p.rank.1 _ p.woodin _ l.1.2.1,h.floor.1⟩
  have right {x a b} (w : V.mem x (V.app W τ)) (m : V.mem (V.ordered a b) x) :
      V.mem b (V.app W τ) := by
    have tr := p.lower.trans p.rank (at_top _ _)
    exact tr _ (tr _ (tr _ w _ m) _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
      ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have fx := right p.parameter t.2.2.2.2.2.2.2.2
  have fr : V.mem f (V.app W τ) := by
    have tr := p.lower.trans p.rank (at_top _ _)
    exact tr _ (tr _ (tr _ (tr _ fx _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
      ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
      ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨ρ,rt,sub⟩ := (p.lower.2 _ (at_top _ _) _).mp fr
  have fm : V.Map f n (V.app W ρ) := by
    have tr := p.lower.trans p.rank (below_top rt)
    refine ⟨t.2.1.1,fun a m => ⟨?_,(t.2.1.2 _ m).2⟩⟩
    exact tr _ (tr _ (sub _ (t.2.1.2 _ m).2) _ ((V.laws.pair_spec _ _ _).mpr (.inr rfl))) _
      ((V.laws.pair_spec _ _ _).mpr (.inr rfl))
  have pref : prefixRanks G δ X (V.app W ρ) γ H A j i τ W A₀ B₀ b := by
    refine ⟨p,?_⟩
    intro n f nw nf
    have nr := p.lower.ordinals p.rank (at_top _ _) _ (p.rank.1 _ y.infinite _ nw)
    obtain ⟨J,z⟩ := V.cartesian n (V.app W ρ)
    have pr := y.product nr (column_level p.lower rt) z
    exact rank_limit_closed_ordered p.lower p.rank h.floor.1 p.parameter
      (rank_subset_mem p.lower pr ((V.laws.power_spec _ _).mp (column_map z nf)))
  obtain ⟨B',K',L',Q',other⟩ := descentBook.make G a₀ X (V.app W ρ) τ W A₀ j
  obtain ⟨β,_,_,_,grow⟩ := other.highRows pref l d₀ t.1 fm
  obtain ⟨P,s⟩ := h.book.bank f β
  refine ⟨pref.onWord t.1 fm,β,P,s,?_⟩
  intro κ kd
  obtain ⟨μ,N,lt,r⟩ := grow _ kd
  have transfer (a) (q : V.atPair L' (V.ordered f (V.ordered μ N)) a) :
      V.atPair L (V.ordered f (V.ordered μ N)) a :=
    (h.book.reply _ _ _).mpr ⟨h.book.words _ _ t.1 t.2.1,((other.reply _ _ _).mp q).2⟩
  exact ⟨μ,N,lt,⟨r.tall,r.large,transfer _ r.early,transfer _ r.late,r.same⟩⟩


end IU13B2.Dyadic.InternalTree.Loom
