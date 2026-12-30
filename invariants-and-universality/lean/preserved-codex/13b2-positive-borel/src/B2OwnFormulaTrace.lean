import B2OwnFormulaMark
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



def deskRun (V : ZFCModel.{0}) (o z P T E f x y : V.obj) :=
  ∃ n u k b, V.mem n o ∧ k = V.succ n ∧ b = V.succ k ∧ V.Map u b P ∧
    V.atPair u z x ∧ V.atPair u k y ∧ ∀ i, V.mem i k → ∀ a c j, j = V.succ i →
      V.atPair u i a → V.atPair u j c → followsPlan V P T E f a c

theorem deskRun.form (V : ZFCModel.{0}) (o z p t e f x y : Nat) :
    V.D (fun s => deskRun V (s o) (s z) (s p) (s t) (s e) (s f) (s x) (s y)) := by
  unfold deskRun followsPlan
  sets16410

theorem deskRun.read :
    deskRun V V.omega V.empty P T E f x y ↔ finiteRun V P T E f x y := by
  constructor
  · rintro ⟨n,u,_,_,a,rfl,rfl,m,h,k,v⟩
    exact ⟨_,_,a,m,h,k,fun i w b c => v i w b c _ rfl⟩
  rintro ⟨n,u,a,m,h,k,v⟩
  refine ⟨_,_,_,_,a,rfl,rfl,m,h,k,?_⟩
  rintro i w b c _ rfl
  exact v i w b c

def deskTrace (V : ZFCModel.{0}) (o z j P T E f e x y : V.obj) :=
  ∃ P' T' E' f' x', V.atPair j P P' ∧ V.atPair j T T' ∧ V.atPair j E E' ∧
    V.atPair j f f' ∧ V.atPair e x x' ∧ deskRun V o z P' T' E' f' x' y

theorem deskTrace.form (V : ZFCModel.{0}) (o z j p t e f u x y : Nat) :
    V.D (fun s => deskTrace V (s o) (s z) (s j) (s p) (s t) (s e) (s f) (s u) (s x) (s y)) := by
  unfold deskTrace
  repeat' first | apply deskRun.form | apply ZFCModel.D.atPair | apply ZFCModel.D.both | apply ZFCModel.D.some

theorem deskTrace.read (h : V.Map j D Y) (m : V.Map e X Y) (a : V.mem P D)
    (b : V.mem T D) (c : V.mem E D) (d : V.mem f D) (l : V.mem x X) :
    deskTrace V V.omega V.empty j P T E f e x y ↔
    finiteRun V (V.app j P) (V.app j T) (V.app j E) (V.app j f) (V.app e x) y := by
  unfold deskTrace
  simp only [deskRun.read]
  constructor
  · rintro ⟨_,_,_,_,_,p,q,r,s,t,g⟩
    rwa [map_at h p,map_at h q,map_at h r,map_at h s,map_at m t]
  exact fun g => ⟨_,_,_,_,_,(h.2 _ a).2,(h.2 _ b).2,(h.2 _ c).2,(h.2 _ d).2,(m.2 _ l).2,g⟩

end IU13B2.Dyadic.InternalTree.Loom
