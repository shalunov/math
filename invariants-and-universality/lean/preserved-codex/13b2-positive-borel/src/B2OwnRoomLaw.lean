import B2OwnRoomBase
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
variable {M₁ M₂ J₁ J₂ T₁ T₂ k₁ k₂ x₁ y₁ z₁ z₂ X₁ X₂ o₀ o₁ o₂ : V.obj}

theorem relativeTicket.action (V : ZFCModel.{0}) (δ a b c S₁ S₂ d Q x y : Nat) :
    relativeTicket V (fun _ s => boardAction V (s δ) (s a) (s b) (s c) (s S₁) (s S₂)
      (s d) (s Q) (s x) (s y)) := by
  simp only [boardAction.join]
  apply relativeTicket.pointRead
  apply relativeTicket.pointRead
  apply relativeTicket.join

def boardRules (V : ZFCModel.{0}) (P T E δ a b c S₁ S₂ d Q : V.obj) :=
  (∀ x, V.mem x T → V.mem x P) ∧
  (∀ x, V.mem x P → (V.mem x T ↔ ¬∃ u v, x = V.ordered u v ∧ u = b)) ∧
  (∀ z, V.mem z E → ∃ x y, z = V.ordered x y ∧ V.mem x P ∧ V.mem y P) ∧
  ∀ x, V.mem x P → ∀ y, V.mem y P →
    (V.atPair E x y ↔ boardAction V δ a b c S₁ S₂ d Q x y)

theorem boardRules.ticket (V : ZFCModel.{0}) :
    relativeTicket V (fun _ s => boardRules V (s 0) (s 1) (s 2) (s 3) (s 4)
      (s 5) (s 6) (s 7) (s 8) (s 9) (s 10)) := by
  unfold boardRules
  repeat' first | apply relativeTicket.action | apply relativeTicket.sub |
    apply relativeTicket.inside | apply relativeTicket.atPair | apply relativeTicket.mem |
    apply relativeTicket.both | apply relativeTicket.iff | apply relativeTicket.neg |
    apply relativeTicket.unpair | apply relativeTicket.eq

theorem boardRules.back :
    (∃ u v, x = V.ordered u v ∧ u = b) ↔ ∃ v, x = V.ordered b v :=
  ⟨by rintro ⟨_,_,e,rfl⟩; exact ⟨_,e⟩,by rintro ⟨_,e⟩; exact ⟨_,_,e,rfl⟩⟩

theorem boardRules.iff (u : V.isTrans P) (h : chartBase V P) :
    boardRules V P T E δ V.empty (V.succ V.empty) (V.succ (V.succ V.empty)) S₁ S₂ d Q ↔
    letterBoard V δ P S₁ S₂ d Q T E := by
  simp only [boardRules,boardRules.back]
  constructor
  · rintro ⟨s,r,l,j⟩
    refine ⟨u,h,fun x => ⟨fun w => ⟨s _ w,(r _ (s _ w)).mp w⟩,
      fun w => (r _ w.1).mpr w.2⟩,fun _ p => ?_,fun _ _ a b => j _ a _ b⟩
    obtain ⟨_,_,e,a,b⟩ := l _ p
    exact ⟨_,_,a,b,e⟩
  intro g
  refine ⟨fun _ m => ((g.turns _).mp m).1,fun _ m => (g.turns _).trans (and_iff_right m),
    fun _ p => ?_,fun _ a _ b => g.edges.2 _ _ a b⟩
  obtain ⟨_,_,a,b,e⟩ := g.edges.1 _ p
  exact ⟨_,_,e,a,b⟩

end IU13B2.Dyadic.InternalTree.Loom
