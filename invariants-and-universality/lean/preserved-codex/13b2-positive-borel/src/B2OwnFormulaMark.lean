import B2OwnFormulaWord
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


variable {J₁ U₁ E₁ C₁ R₁ F₁ A₁ L₀ L₁ D₀ D₁ E₀ W₀ R₀ : V.obj}
variable {a₂ : issuedArena G a₀ ξ}

variable {M₁ M₂ J₂ x₁ y₁ X₁ X₂ O₁ O₂ R₂ : V.obj}
variable {s₁ : arenaSetup a₂ D i J K F A f}

variable {s₂ s₃ s₄ : turnState V} {b₂ b₃ b₄ : turnRecord V} {bit : Prop}

def deskMark (V : ZFCModel.{0})
    (o z D T ξ K i X j n x y R m p l B k g w t e E : V.obj) :=
  (l = z ∧ B = X ∧ k = j ∧ w = t ∧ e = E) ∨
  V.mem w t ∧ ∃ B₀ k₀ g₀ w₀ t₀ u v a b, V.mem p n ∧ V.atPair R p a ∧
    deskRow V B₀ k₀ g₀ w₀ t₀ a ∧ V.mem t₀ l ∧ deskStep V o B₀ X B e w z o w₀ ∧
    deskRoute V D k₀ e k ∧ V.atPair e g₀ b ∧ V.sub b g ∧ takeBits V x l u ∧
    takeBits V y l v ∧ deskWord V B k T ξ K i m l u v g

theorem deskMark.form (V : ZFCModel.{0}) (o z d t h i a x j n u v r m p l b k g w s₀ e f : Nat) :
    V.D (fun s => deskMark V (s o) (s z) (s d) (s t) (s h) (s i) (s a) (s x) (s j) (s n) (s u) (s v) (s r) (s m) (s p) (s l) (s b) (s k) (s g) (s w) (s s₀) (s e) (s f)) := by
  unfold deskMark takeBits
  repeat' first | apply deskRow.form | apply deskStep.form | apply deskRoute.form | apply deskWord.form | apply ZFCModel.D.atom | apply ZFCModel.D.equal | apply ZFCModel.D.sub | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.either | apply ZFCModel.D.iff | apply ZFCModel.D.some | apply ZFCModel.D.every

theorem deskMark.read (r : arenaSetup a₂ D i J K F A f)
    (a : turnState.live a₂ D J s₂) (d : V.Map b₂.k D b₂.B) :
    deskMark V V.omega V.empty D a₂.X ξ a₂.K a₂.j s₂.X s₂.j s₂.n s₂.x s₂.y s₂.R
      m b₂.p b₂.l b₂.B b₂.k b₂.g b₂.w b₂.t b₂.e b₂.E ↔
    pathMarker a₂ D s₂.X s₂.j s₂.n s₂.x s₂.y s₂.R
      m b₂.p b₂.l b₂.B b₂.k b₂.g b₂.w b₂.t b₂.e b₂.E := by
  unfold deskMark pathMarker
  obtain ⟨U,M⟩ := pathNow.rows a
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  simp only [deskWord.read r d,deskStep.forth,deskRow.read]
  constructor
  · rintro ⟨B,k,g,w,t,u,v,_,_,p,l,y,c,q,s,h,x,z⟩
    have e := (map_at M l).trans y
    obtain ⟨k₀,_⟩ := deskRoute.previous r a p e
    exact ⟨_,_,_,_,_,_,_,p,e,c,q,(deskRoute.read k₀ q.arrow.1 d).mp s,by rwa [map_at q.arrow.1 h],z⟩
  rintro ⟨B,k,g,w,t,u,v,p,l,c,q,s,x,z⟩
  obtain ⟨k₀,g₀⟩ := deskRoute.previous r a p l
  exact ⟨_,_,_,_,_,_,_,_,_,p,(M.2 _ p).2,l,c,q,(deskRoute.read k₀ q.arrow.1 d).mpr s,
    (q.arrow.1.2 _ g₀).2,x,z⟩

end IU13B2.Dyadic.InternalTree.Loom
