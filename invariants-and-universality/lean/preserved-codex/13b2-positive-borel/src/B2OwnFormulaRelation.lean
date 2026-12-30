import B2OwnFormulaEdge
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

def deskRelation (V : ZFCModel.{0}) (o z D δ κ ρ H T ξ K I P L A f Y a b : V.obj) :=
  ∃ X j θ n x y M J R X' j' θ' n' x' y' M' J' R' p e E w t B k g l, deskEdge V o z D δ κ ρ H T ξ K I P L A f Y a b
      (turnState.mk X j θ n x y M J R)
      (turnState.mk X' j' θ' n' x' y' M' J' R')
      (turnRecord.mk p e E w t B k g l)

theorem deskRelation.form (V : ZFCModel.{0}) (o z D δ κ ρ H T ξ K I P L A f Y a b : Nat) :
    V.D (fun s => deskRelation V (s o) (s z) (s D) (s δ) (s κ) (s ρ) (s H) (s T) (s ξ) (s K) (s I) (s P) (s L) (s A) (s f) (s Y) (s a) (s b)) := by
  unfold deskRelation
  repeat' first | apply deskEdge.form | apply ZFCModel.D.some

theorem deskRelation.read (r : arenaSetup a₂ D i J K F A f)
    (h : deskSpace a₂ D J Z X) (u : V.mem a X) (v : V.mem b X)
    (o : bit ↔ Y = V.empty) :
    deskRelation V V.omega V.empty D δ a₂.κ a₂.ρ (V.app a₀.H a₂.ρ) a₂.X ξ a₂.K a₂.j (V.app a₀.H δ) a₂.T a₂.E f Y a b ↔ turnMove a₂ D f a b bit := by
  constructor
  · rintro ⟨X,j,θ,n,x,y,M,J,R,X',j',θ',n',x',y',M',J',R',p,e,E,w,t,B,k,g,l,g⟩
    obtain ⟨⟨p,h₀⟩,h₁,w,l⟩ := deskEdge.read.mp g
    rw [h₀] at u
    rw [h₁] at v
    exact ⟨_,_,_,_,h₀,h₁,(deskLink.read r (h.targets u).1 (h.targets v).1).mp l,w.trans o.symm⟩
  rintro ⟨s,t,c,p,h₀,h₁,w,l⟩
  rw [h₀] at u
  rw [h₁] at v
  exact ⟨s.X,s.j,s.θ,s.n,s.x,s.y,s.M,s.J,s.R,t.X,t.j,t.θ,t.n,t.x,t.y,t.M,t.J,t.R,
    c.p,c.e,c.E,c.w,c.t,c.B,c.k,c.g,c.l,
    deskEdge.read.mpr ⟨⟨_,h₀⟩,h₁,l.trans o,(deskLink.read r (h.targets u).1 (h.targets v).1).mpr w⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
