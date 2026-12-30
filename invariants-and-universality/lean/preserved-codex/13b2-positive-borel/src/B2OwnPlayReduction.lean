import B2OwnPlayRoot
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


def lostWord (V : ZFCModel.{0}) :=
  ∃ A γ J, V.Ordinal γ ∧ V.sub A γ ∧
    forcingTail V (sharpLiteralConstructible V A) J (fun y => y = A) γ ∧
    ∀ w, ¬sharpEMCheck V A w

theorem originalSign.word_or_pair [Countable V.obj] (r : originalSign V R)
    (t : allLiteralTails V) (M : Presentation O) :
    lostWord V ∨ ∃ ξ P Q, projectionWitness M R ξ P Q := by
  obtain ⟨γ,T,U,d,e,K,L,B,β,X,Z,𝒥,π,κ,ξ,P,Q,c,x,w⟩ := r.actual_axes t M
  by_cases p : lostWord V
  · exact .inl p
  refine .inr ⟨ξ,P,Q,⟨π,κ,γ,T,U,x⟩,?_⟩
  intro _ g
  exact ⟨(w g).2.1.mpr (fun s => p (c.code_needed t s)),(w g).2.2⟩

/-- The two obstructions are separated on the actual final model.
    The word obstruction involves only bounded ordinal marks. -/
theorem paired_word_game
    (s : IU16410.Consistent (fun V =>
      (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery sharpEMTheta))) :
    IU16410.Consistent pairedResult ∨ ∃ V : ZFCModel.{0}, Countable V.obj ∧
      ∃ δ, Woodin V δ ∧ V.mem V.omegaTwo δ ∧ allLiteralTails V ∧
        (lostWord V ∨ ∃ a : actualAlphabet V δ, ∃ R ξ P Q,
          obstructedSign V a R ∧ projectionWitness (levyPresentation V δ) R ξ P Q) := by
  obtain ⟨M,k,r⟩ := s
  obtain ⟨δ,w⟩ := countable_woodin k
  let V := Cross.hull M
  have c : Countable V.obj := Cross.small_hull M
  have h : silverHolds V (silverEvery sharpEMTheta) := (silver_hull M _).mpr r
  obtain ⟨_,z,_,_,_,_,_,_,_,_,sys,_,_,g,p,b,m,_,t,d⟩ :=
    prepared_run w ((sharp_actual_em_theta_ground V).obtainAll h)
  let N := Cross.graph sys.iter.orderOn
  by_cases f : finalDecisions N g
  · exact .inl ⟨_,d f⟩
  refine .inr ⟨_,m,_,p,b,t,?_⟩
  obtain ⟨a⟩ := actualAlphabet.make p
  obtain ⟨R,u⟩ := final_obstruction a f
  rcases u.1.word_or_pair t (levyPresentation _ _) with i|⟨_,_,_,l⟩
  · exact .inl i
  exact .inr ⟨a,R,_,_,_,u,l⟩

end IU13B2.Dyadic.InternalTree.Loom
