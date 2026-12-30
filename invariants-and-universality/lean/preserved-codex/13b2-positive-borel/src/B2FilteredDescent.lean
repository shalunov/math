import B2FilteredClock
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

theorem tagPolicy.ledger (l : Woodin V δ) (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx rules PP II JJ)
    (filter₀ : secondFilter a₀.ext rules PP (a₀.emb.j (V.app a₀.H δ)) yy RR)
    (imap : a₀.ext.Map II a₀.ext.omega a₀.ext.omega)
    (choose : ∀ i, a₀.ext.mem i a₀.ext.omega →
      LeastLegal a₀.ext RR a₀.F (a₀.ext.app PP i) (a₀.ext.app II i))
    (jmap : a₀.ext.Map JJ a₀.ext.omega (a₀.emb.j (V.app a₀.H δ)))
    (reply : ∀ i, a₀.ext.mem i a₀.ext.omega →
      a₀.ext.atPair (a₀.emb.j Q) (a₀.ext.app a₀.F (a₀.ext.app II i)) (a₀.ext.app JJ i)) :
    responseLedger a₀ d Q RR PP II JJ := by
  have r := lift_map a₀.emb d₀.1
  refine ⟨choiceRun.from_steps imap a₀.table.1 r choose ?_
    (fun _ v => (z.nextChoice filter₀ imap choose v).1),jmap,reply,?_⟩
  · intro n u
    have t := (r.2 _ (a₀.table.1.2 _ (imap.2 _ u).1).1).1
    obtain ⟨k,a,e⟩ := (a₀.emb.members _ _).mp t
    rw [← e]
    exact Rise.trans_image a₀.emb (ord_mem l.1.1.1 a).1
  exact fun _ _ _ _ _ _ v => z.clock filter₀ imap choose v _ _ _ _ _

theorem descentBook.twoInputs
    (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (p₀ : prefixRanks G δ X ξ γ H A j i τ W A₀ B₀ b)
    (l : Woodin V δ) (s₀ : entrySymbol G c) (q : cofinalSystems a₀ d)
    (d₀ : lengthRead V δ (V.app a₀.H δ) d)
    (z : tagPolicy G a₀ d c X ξ τ W A₀ j K L xx rules PP II JJ)
    (filter₀ : secondFilter a₀.ext rules PP (a₀.emb.j (V.app a₀.H δ)) yy RR)
    (imap : a₀.ext.Map II a₀.ext.omega a₀.ext.omega)
    (choose : ∀ i, a₀.ext.mem i a₀.ext.omega →
      LeastLegal a₀.ext RR a₀.F (a₀.ext.app PP i) (a₀.ext.app II i))
    (jmap : a₀.ext.Map JJ a₀.ext.omega (a₀.emb.j (V.app a₀.H δ)))
    (reply : ∀ i, a₀.ext.mem i a₀.ext.omega →
      a₀.ext.atPair (a₀.emb.j Q) (a₀.ext.app a₀.F (a₀.ext.app II i)) (a₀.ext.app JJ i))
    (tree : levelTree a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)) :
    ∃ U H' T, finiteChallenge a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)
      RR a₀.F PP II (a₀.emb.j d) U H' T ∧ ¬ordinalProjection a₀.ext (a₀.emb.j ξ) (a₀.emb.j X) xx yy := by
  have t := z.ledger l d₀ filter₀ imap choose jmap reply
  obtain ⟨U,T,u⟩ := visibleColumns.make (a₀.emb.j ξ) yy (a₀.emb.j B) (a₀.emb.j (V.succ j))
    (a₀.emb.j K) (a₀.emb.j L) a₀.table.1 imap jmap
  have a : finiteChallenge a₀.ext (a₀.emb.j ξ) (sectionLevels a₀.ext (a₀.emb.j X) xx yy)
      RR a₀.F PP II (a₀.emb.j d) U (a₀.emb.j (V.succ j)) T := by
    refine ⟨⟨_,(sectionLevels.read _ _ _ _).1⟩,tree,fun _ => h.initial z u,?_,?_⟩
    · exact fun _ _ _ _ => h.shrink p₀ l t u
    exact fun _ _ _ _ _ w v e n b' r _ => h.filteredChild p₀ l t u z filter₀ s₀ q d₀ w v e n b' r
  exact ⟨_,_,_,a,fun v => a.avoid t.run a₀.table.1 (sectionLevels.passes.mpr v)⟩


end IU13B2.Dyadic.InternalTree.Loom
