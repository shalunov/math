import B2GameRound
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


theorem finiteRun.round (g : V.mem x P)
    (i : followsPlan V P T E f x a)
    (j : followsPlan V P T E f a b)
    (k : followsPlan V P T E f b y) : finiteRun V P T E f x y := by
  have w := V.laws.infinity.1.1
  have u := V.laws.infinity.1.2 _ w
  have v := V.laws.infinity.1.2 _ u
  obtain ⟨u',p⟩ := ((runAt.start g T E f).add w i |>.add u j |>.add v k)
  exact ⟨_,u',v,p⟩

def policyRound (V : ZFCModel.{0}) (P T E f x y : V.obj) :=
  V.mem x P ∧ V.mem x T ∧ V.mem (V.app f x) P ∧ V.atPair E x (V.app f x) ∧
  V.atPair f x (V.app f x) ∧ ¬V.mem (V.app f x) T ∧
  ∃ b, V.mem b P ∧ V.mem b T ∧ V.atPair E (V.app f x) b ∧
    V.mem y P ∧ V.atPair f b y ∧ V.atPair E b y

theorem policyRound.finite (t : policyRound V P T E f x y) :
    finiteRun V P T E f x y := by
  obtain ⟨u,_,h,i,j,k,b,v,_,a,q,s,e⟩ := t
  exact finiteRun.round u ⟨h,i,fun _ => j⟩ ⟨v,a,fun m => (k m).elim⟩ ⟨q,e,fun _ => s⟩

theorem openPlan.round (p : openPlan V P T E z G₁ K F A f)
    (g : V.mem x G₁) (m : V.mem x T) (c : ¬V.mem (V.app f x) T)
    (v : V.mem b P) (t : V.mem b T) (e : V.atPair E (V.app f x) b) :
    policyRound V P T E f x (V.app f b) ∧ V.mem (V.app f b) G₁ ∧
      V.mem (V.app F (V.app f b)) (V.app F x) := by
  have i := (p.turns _).mpr ⟨g,m⟩
  have h := p.policy.2 x i
  have j := (p.turns _).mpr ⟨(p.opponent _ _ h.1 c v e).1,t⟩
  have l := p.policy.2 b j
  have s : policyRound V P T E f x (V.app f b) :=
    ⟨p.inside _ g,m,p.inside _ h.1,(p.lower _ i).1,h.2,c,b,v,t,e,
      p.inside _ l.1,l.2,(p.lower _ j).1⟩
  exact ⟨s,p.run g s.finite⟩

end IU13B2.Dyadic.InternalTree.Loom
