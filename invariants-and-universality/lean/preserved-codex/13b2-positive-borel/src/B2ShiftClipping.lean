import B2ShiftAccepted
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

/-- The small clipping chosen at the earlier realization works at both
    of the original heights, with the literal width and word unchanged. -/
theorem arenaRanks.expand (p₀ : arenaRanks G δ X γ H A j i τ W A₀ B₀ b)
    (l : Inaccessible V δ) (v : levels V δ L)
    (e : ∀ c z, V.mem c G.C → V.mem z A₀ → (V.atPair R c z ↔ V.atPair T c z))
    (k : V.mem κ δ) (n : namedClipping G L δ X (V.app W τ) R κ N) :
    namedClipping G L δ X (V.app H γ) T κ N := by
  intro c z
  rw [n]
  refine and_congr_right fun cc => and_congr_right fun m => ?_
  have sub : V.sub (V.app L δ) (V.app W τ) := by
    rw [← p₀.lower.agree v p₀.rank (below_top p₀.woodin) (at_top _ _)]
    exact p₀.lower.mono p₀.rank (at_top _ _) p₀.woodin
  have q : V.Map z V.omega (V.app W τ) :=
    ⟨m.1,fun _ h => ⟨sub _ (v.mono l.1.1 (at_top _ _) k _ (m.2 _ h).1),(m.2 _ h).2⟩⟩
  obtain ⟨f,a,u⟩ := sharp_assignment_push_exists (sub _ (v.ordinals l.1.1 (at_top _ _) _ k)) q
  obtain ⟨g,h,w⟩ := sharp_assignment_push_exists (p₀.lower.ordinals p₀.rank (at_top _ _) _ p₀.woodin) a
  obtain ⟨y,s,t⟩ := sharp_assignment_push_exists p₀.parameter h
  have lift {x} (f : V.Map x V.omega (V.app W τ)) : V.Map x V.omega (V.app H γ) :=
    ⟨f.1,fun _ g => ⟨p₀.contain.1 _ (f.2 _ g).1,(f.2 _ g).2⟩⟩
  rw [typeTrial.read q a h s u w t,typeTrial.read (lift q) (lift a) (lift h) (lift s) u w t]
  exact e _ _ cc ((p₀.inputs _).mpr s)

end IU13B2.Dyadic.InternalTree.Loom
