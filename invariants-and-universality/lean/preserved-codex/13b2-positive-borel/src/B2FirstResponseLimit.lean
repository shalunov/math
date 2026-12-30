import B2FinalSigns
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ} {A₀ : V.obj}

/-- The whole restricted marked diagram at the chosen first response
    cannot be carried unchanged to a second lower realization. -/
theorem firstTypeLevel.stops (p : firstTypeLevel V (replyType V) (playEnv V K A τ) R β)
    (o : V.Ordinal j) (v : V.mem τ j) (q : V.mem j β)
    (s : playRow V K A B j (plusThree V j) U D T) :
    ∃ c z, V.mem c K ∧ V.mem z A ∧ ¬ (V.atPair R c z ↔ V.atPair T c z) := by
  by_contra y
  apply p.2 j q
  obtain ⟨H,h,rfl⟩ := s.localRank
  obtain ⟨_,m⟩ := h.1
  obtain ⟨E,e⟩ := s.truth
  refine ⟨o,v,_,_,_,rfl,rfl,rfl,H,_,E,D,(levels_code s.height).mpr h,
    (m.2 _ (at_top _ _)).2,e,?_⟩
  intro c cc z za
  have eq : V.atPair R c z ↔ V.atPair T c z :=
    Classical.byContradiction fun no => y ⟨c,z,cc,za,no⟩
  exact eq.trans (s.reads c z cc za)

theorem liveResponse.obstruction
    (h : liveResponse G a₀ X γ H A j i τ W A₀ b β)
    (stock : ∀ z, V.mem z A₀ ↔ V.Map z V.omega (V.app W τ)) :
    ∃ R U D, playRow V G.C A₀ (V.app W τ) β (plusThree V β) U D R ∧
      ∀ l T Y J, V.Ordinal l → V.mem τ l → V.mem l β →
        playRow V G.C A₀ (V.app W τ) l (plusThree V l) Y J T →
        ∃ c z f g, V.mem c G.C ∧ V.Map z V.omega (V.app W τ) ∧
          V.Map f V.omega U ∧ V.Map g V.omega Y ∧
          sharpAssignmentPush V z f β ∧ sharpAssignmentPush V z g l ∧
          ¬ (V.atPair D c f ↔ V.atPair J c g) := by
  obtain ⟨_,_,_,_,R,_,_,_,_,_,U,D,p,s,_⟩ := h
  refine ⟨R,U,D,s,?_⟩
  intro l T Y J o t m u
  obtain ⟨c,z,k,q,d⟩ := firstTypeLevel.stops p o t m u
  have w := (stock z).mp q
  obtain ⟨f,v₀,a,r⟩ := s.expose k q w
  obtain ⟨g,v₁,a',r'⟩ := u.expose k q w
  exact ⟨c,z,f,g,k,w,v₀,v₁,a,a',fun e => d (r.trans (e.trans r'.symm))⟩


end IU13B2.Dyadic.InternalTree.Loom
