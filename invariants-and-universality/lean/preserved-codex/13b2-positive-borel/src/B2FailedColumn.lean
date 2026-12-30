import B2FirstViolation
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

def badReply (V : ZFCModel.{0}) (j K L B m r : V.obj) :=
  (¬∃ κ μ a b, m = V.ordered κ a ∧ r = V.ordered μ b ∧ V.mem μ κ) ∨
  ∃ f α, V.mem f B ∧ V.mem α (V.succ j) ∧ V.atPair K (V.ordered f m) α ∧
    (∀ i, V.mem i α → ¬V.atPair K (V.ordered f m) i) ∧
    (∀ β, V.atPair L (V.ordered f r) β → ¬V.mem (V.succ (V.succ β)) α)

theorem badReply.exact :
    badReply V j K L B m r ↔ ¬replySubtype V (V.succ j) K L B m r := by
  constructor
  · rintro (n|⟨f,α,u,v,g,t,p⟩) ⟨w,h⟩
    · exact n w
    obtain ⟨β,_,_,e,rfl,rfl,k⟩ := h _ _ _ _ u rfl rfl v g t
    exact p _ e k
  intro n
  by_contra q
  apply n
  refine ⟨Classical.byContradiction fun c => q (.inl c),?_⟩
  rintro f _ _ α u rfl rfl v g t
  by_contra y
  exact q (.inr ⟨f,α,u,v,g,t,fun β s l => y ⟨β,_,_,s,rfl,rfl,l⟩⟩)

theorem descentBook.badAt (h : descentBook G a₀ X ξ τ W A₀ j B K L Q)
    (a : a₀.ext.Map II a₀.ext.omega a₀.ext.omega)
    (b' : a₀.ext.Map JJ a₀.ext.omega (a₀.emb.j (V.app a₀.H δ)))
    (x : firstViolation a₀.ext a₀.F II JJ (a₀.emb.j Q) nn) :
    ∃ m r, a₀.emb.j m = a₀.ext.app a₀.F (a₀.ext.app II nn) ∧
      a₀.emb.j r = a₀.ext.app JJ nn ∧ badReply V j K L B m r := by
  obtain ⟨m,y,e⟩ := (a₀.emb.members _ _).mp (a₀.table.1.2 _ (a.2 _ x.1).1).1
  obtain ⟨r,z,g⟩ := (a₀.emb.members _ _).mp (b'.2 _ x.1).1
  refine ⟨m,r,e,g,badReply.exact.mpr fun u => x.2.1 ?_⟩
  rw [← e,← g,columnInclusion]
  exact (h.rule.2 _ _ y z).mpr u


end IU13B2.Dyadic.InternalTree.Loom
