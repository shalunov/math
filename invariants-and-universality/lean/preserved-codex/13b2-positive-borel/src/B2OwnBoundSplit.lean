import B2OwnBoundClock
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

variable {a₄ : V.obj → turnState V} {b₅ : V.obj → turnRecord V}

theorem timeCode.fields {a b c d e : V.obj → V.obj}
    (r : timeCode V (fun n => historyRow V (a n) (b n) (c n) (d n) (e n))) :
    timeCode V a ∧ timeCode V b ∧ timeCode V c ∧ timeCode V d ∧ timeCode V e := by
  unfold historyRow at r
  obtain ⟨aa,t⟩ := r.split
  obtain ⟨bb,t⟩ := t.split
  obtain ⟨cc,t⟩ := t.split
  exact ⟨aa,bb,cc,t.split⟩

theorem turnCodes.ofPath {v : V.obj → V.obj}
    (m : V.Map U V.omega X)
    (s : ∀ n, V.mem n V.omega → V.app U n = V.ordered (a₄ n).code (v n))
    (h : ∀ n, V.mem n V.omega → v (V.succ n) = (b₅ n).code) :
    turnCodes V a₄ b₅ ∧ timeCode V (fun n => (a₄ n).R) := by
  have t : timeCode V (fun n => V.ordered (a₄ n).code (v n)) := ⟨_,_,m,s⟩
  obtain ⟨l,r⟩ := t.split
  obtain ⟨H,Y,a,b⟩ := r.shift
  have z : timeCode V (fun n => (b₅ n).code) :=
    ⟨H,Y,a,fun n w => (b n w).trans (h _ w)⟩
  unfold turnState.code at l
  unfold turnRecord.code turnRecord.row at z
  obtain ⟨left,lm,_,state,rows⟩ := l.fields
  obtain ⟨p,e,E,w,rec₀⟩ := z.fields
  obtain ⟨right,rm,g,t,d⟩ := rec₀.fields
  exact ⟨⟨left,right,lm,rm,e,E,w,t,p,state,g,d⟩,rows⟩

def turnDesk (a : issuedArena G a₀ ξ) (D J Z q : V.obj) :=
  ∃ s v, turnState.ready a D J Z s ∧ V.mem v Z ∧ q = V.ordered s.code v

def turnMove (a : issuedArena G a₀ ξ) (D f q q' : V.obj) (bit : Prop) :=
  ∃ (s t : turnState V) (b : turnRecord V) (v : V.obj),
    q = V.ordered s.code v ∧ q' = V.ordered t.code b.code ∧
    turnLink a D f s t b ∧ (V.mem s.n t.x ↔ bit)

def turnOrigin (a : issuedArena G a₀ ξ) (D i : V.obj) :=
  V.ordered (turnState.start a D i).code V.empty

end IU13B2.Dyadic.InternalTree.Loom
