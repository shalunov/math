import B2OwnShiftArena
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



theorem issuedArena.plan (a : issuedArena G a₀ ξ) :
    ∃ J K F A f, openPlan V (V.app a₀.H δ) a.T a.E (boardStart V) J K F A f := by
  rcases a.board.plans with p|⟨_,_,_,v⟩
  · exact p
  exact (a.contest.noChallenge (a.board.challenge v a.codes a.book a.woodin a.read a.menu
    a.below a.sep a.contest.root a.contest.image)).elim

def actualOpenBoard (V : ZFCModel.{0}) :=
  pairedResult V ∨ ∃ δ, ∃ a : actualAlphabet V δ, ∃ G : SharpEMDecoder V,
    ∃ ξ, ∃ u : issuedArena G a ξ, ∃ J K F A f,
      openPlan V (V.app a.H δ) u.T u.E (boardStart V) J K F A f

theorem actualBoardCase.issued (h : IU16410.Consistent actualBoardCase) :
    IU16410.Consistent actualOpenBoard := by
  obtain ⟨V,h⟩ := h
  refine ⟨V,?_⟩
  rcases h with l|⟨δ,a,G,_,_,ξ,_,_,w⟩
  · exact .inl l
  obtain ⟨v⟩ := w.arena
  exact .inr ⟨δ,a,G,ξ,v,v.plan⟩

theorem sharp_open_board (s : IU16410.Consistent (fun V =>
    (∃ δ, Woodin V δ) ∧ silverHolds V (silverEvery sharpEMTheta))) :
    IU16410.Consistent actualOpenBoard :=
  actualBoardCase.issued (sharp_board_case s)

theorem sizeKappaGood.open_board (u : sizeKappaGood V κ) (w : Woodin V δ)
    (d : V.mem δ κ) (a : Inaccessible V κ) : IU16410.Consistent actualOpenBoard :=
  actualBoardCase.issued (u.board_case w d a)

end IU13B2.Dyadic.InternalTree.Loom
