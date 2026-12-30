import B2OwnBoardMake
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


theorem boardTable.total
    (z : boardTable V δ (V.app a₀.H δ) S₁ S₂ d G₁ Y R)
    (s : roundCodes G a₀.H κ c Z₂ q Z₀ J₁ W₁ Z₁)
    (h : firstBook G a₀ X ξ γ H A j i τ W A₀ B₀ b B K L Q)
    (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (menu : letterMenu G a₀ c q Z₀ ρ K L j S₁ S₂)
    (root : V.mem (V.ordered V.empty (V.ordered V.empty (V.ordered V.empty V.empty))) X)
    (rd : V.mem ρ δ) (kr : V.mem κ ρ) :
    ∀ u, V.mem u Y → ∃ m, V.mem m (V.app a₀.H δ) ∧ V.atPair R u m := by
  intro u v
  obtain ⟨n,x,y,M₁,J,rfl,g⟩ := (z.entries _).mp v
  have bound : ∃ θ, V.mem θ δ ∧ ∀ i, V.mem i V.omega → n = V.succ i →
      V.app d (V.app M₁ i) = θ := by
    rcases omega_split g.time with e|⟨p,w,t⟩
    · refine ⟨_,rd,?_⟩
      intro i _ f
      have a := at_top V i
      rw [←f,e] at a
      exact (V.laws.empty_spec i a).elim
    refine ⟨_,(d₀.1.2 _ (g.issues.2 p (t.symm ▸ at_top V p)).1).1,?_⟩
    intro i wi f
    rw [V.succ_inj wi w (f.symm.trans t)]
  obtain ⟨θ,td,a⟩ := bound
  obtain ⟨m,μ,ms,gt,_,eq⟩ := s.startsAbove h l d₀ menu root rd kr td
  obtain ⟨md,op⟩ := (menu.first m).mp ms
  obtain ⟨κ,N,tag,_,kd,_⟩ := startEntry.test.mp op
  refine ⟨_,md,(z.moves _ _ _ _ _ g _ md).mpr ⟨⟨_,_,_,_,_,tag,kd,.inl ⟨ms,rfl⟩⟩,
    _,(d₀.1.2 _ md).2,(upToNow.exact g.issues d₀.1 g.time).mpr ?_⟩⟩
  intro i w f
  rwa [a _ w f,eq]

end IU13B2.Dyadic.InternalTree.Loom
