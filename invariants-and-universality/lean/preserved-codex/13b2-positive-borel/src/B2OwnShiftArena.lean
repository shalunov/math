import B2OwnShiftRoot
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



/-- One actual board, with the sign already chosen. The upper code and
    parameters of the first book stay fixed throughout the play. -/
structure issuedArena (G : SharpEMDecoder V) (a : actualAlphabet V δ) (ξ : V.obj) where
  woodin : Woodin V δ
  height : V.Ordinal ξ
  above : V.mem δ ξ
  X : V.obj
  contest : shiftedContest a ξ X
  d : V.obj
  read : lengthRead V δ (V.app a.H δ) d
  κ : V.obj
  ρ : V.obj
  sep : V.mem κ ρ
  wide : Inaccessible V ρ
  below : V.mem ρ δ
  c : V.obj
  Z₂ : V.obj
  q : V.obj
  Z₀ : V.obj
  G₁ : V.obj
  W₁ : V.obj
  Z₁ : V.obj
  codes : roundCodes G a.H κ c Z₂ q Z₀ G₁ W₁ Z₁
  γ : V.obj
  H : V.obj
  A : V.obj
  j : V.obj
  i : V.obj
  τ : V.obj
  W : V.obj
  A₀ : V.obj
  B₀ : V.obj
  b : V.obj
  B : V.obj
  K : V.obj
  L : V.obj
  Q : V.obj
  book : firstBook G a X ξ γ H A j i τ W A₀ B₀ b B K L Q
  S₁ : V.obj
  S₂ : V.obj
  menu : letterMenu G a c q Z₀ ρ K L j S₁ S₂
  T : V.obj
  E : V.obj
  board : letterBoard V δ (V.app a.H δ) S₁ S₂ d Q T E

theorem boardCase.arena (u : boardCase G a₀ d c ξ P Q) :
    Nonempty (issuedArena G a₀ ξ) := by
  obtain ⟨X,p⟩ := u.contest
  obtain ⟨κ,_,kd,h,_⟩ := a₀.highCover u.woodin u.room
  obtain ⟨ρ,kr,rd,l,_⟩ := a₀.highCover u.woodin kd
  obtain ⟨_,q,Z₀,_,_,_,codes⟩ := roundCodes.make a₀ u.woodin h kd u.symbol
  obtain ⟨_,_,_,j,_,_,_,_,_,_,_,K,L,Q₀,book⟩ := firstBook.make G a₀ u.literal u.woodin.1 X ξ
  have tr := a₀.levelsOk.trans u.woodin.1.1.1 (at_top _ _)
  have base := chartBase.rank u.woodin.1 a₀.levelsOk
  obtain ⟨S₁,S₂,menu⟩ := letterMenu.make G a₀ c q Z₀ ρ K L j
  obtain ⟨_,_,board⟩ := letterBoard.make tr base δ S₁ S₂ d Q₀
  exact ⟨⟨u.woodin,u.height,u.above,X,p,d,u.read,κ,ρ,kr,l,rd,c,_,_,_,_,_,_,codes,
    _,_,_,_,_,_,_,_,_,_,_,_,_,_,book,_,_,menu,_,_,board⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
