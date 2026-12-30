import B2SubtreeIssued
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


theorem relativeTicket.anyEdge (i : Nat)
    {C : V.obj → (Nat → V.obj) → V.obj → V.obj → Prop}
    (h : relativeTicket V (fun X s => C X (fun n => s (n + 1 + 1)) (s 1) (s 0))) :
    relativeTicket V (fun X s => ∃ x y, V.atPair (s i) x y ∧ C X s x y) := by
  have p := relativeTicket.eachEdge i (C:=fun X s x y => ¬C X s x y) h.neg
  exact p.neg.congr (by intro u s; simp)

def subtreeTest (V : ZFCModel.{0}) (f g B : V.obj) :=
  (∀ z, V.mem z B → ∃ i k, z = V.ordered i k ∧
    ∃ x, V.atPair f i x ∧ ∃ y, V.atPair g k y ∧ V.mem x y) ∧
  ∀ i x, V.atPair f i x → ∀ k y, V.atPair g k y → V.mem x y → V.atPair B i k

theorem subtreeTest.iff : subtreeTest V f L B ↔ ShortBinaryTest V f L B false := by
  constructor
  · intro t z
    constructor
    · intro w
      obtain ⟨i,k,u,x,l,y,m,v⟩ := t.1 _ w
      exact ⟨_,_,_,_,l,m,u,v⟩
    rintro ⟨i,k,x,y,l,m,rfl,v⟩
    exact t.2 _ _ l _ _ m v
  intro h
  constructor
  · intro z u
    obtain ⟨i,k,x,y,l,m,r,v⟩ := (h z).mp u
    exact ⟨_,_,r,_,l,_,m,v⟩
  exact fun _ _ l _ _ m v => (h _).mpr ⟨_,_,_,_,l,m,rfl,v⟩

theorem subtreeTest.ticket (V : ZFCModel.{0}) (i j k : Nat) :
    relativeTicket V (fun _ s => ShortBinaryTest V (s i) (s j) (s k) false) := by
  have p : relativeTicket V (fun _ s => subtreeTest V (s i) (s j) (s k)) := by
    unfold subtreeTest
    repeat' first | apply relativeTicket.inside | apply relativeTicket.unpair |
      apply relativeTicket.output | apply relativeTicket.mem | apply relativeTicket.atPair |
      apply relativeTicket.both | apply relativeTicket.eachEdge | apply relativeTicket.imp
  exact p.congr (fun _ _ => subtreeTest.iff)

theorem shortReadTicket (V : ZFCModel.{0}) (i j k : Nat) :
    relativeTicket V (fun _ s => ShortExtenderRead V (s i) (s j) (s k) false) := by
  have p : relativeTicket V (fun _ s => ∃ f a, s j = V.ordered f a ∧
      ∃ g b, s k = V.ordered g b ∧ ∃ C D, V.atPair (s i) C D ∧
        ShortBinaryTest V f g C false ∧ V.atPair D a b) := by
    apply relativeTicket.unpair
    apply relativeTicket.unpair
    apply relativeTicket.anyEdge
    exact (subtreeTest.ticket _ _ _ _).both (relativeTicket.atPair _ _ _ _)
  apply p.congr
  intro U s
  exact ⟨fun ⟨f,a,r,g,b,t,C,D,w,u,v⟩ => ⟨f,g,a,b,C,D,r,t,u,w,v⟩,
    fun ⟨f,g,a,b,C,D,r,t,u,w,v⟩ => ⟨f,a,r,g,b,t,C,D,w,u,v⟩⟩

end IU13B2.Dyadic.InternalTree.Loom
