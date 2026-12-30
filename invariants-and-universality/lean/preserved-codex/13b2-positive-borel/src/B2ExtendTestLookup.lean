import B2ExtendTestNumbers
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


def slotEntry (V : ZFCModel.{0}) (U W H a i k : V.obj) :=
  rowAssertion V U W H (fun s => V.atPair (V.app s a) (V.app s i) (V.app s k))
    (fun s => V.atPair (V.app s a) (V.app s i) (V.app s k))

def lookupEntry (V : ZFCModel.{0}) (a k s : V.obj) :=
  ∃ f, V.atPair s a f ∧ ∃ y, V.atPair s k y ∧ V.atPair f k y

theorem slotEntry.read (s : V.Map x m X) (l : V.mem a m) (r : V.mem i m)
    (t : V.mem k m) (ne : a ≠ i) (nu : k ≠ i) (kx : V.mem k X) :
    (∃ b, (V.atPair b i k ∧ V.atPair (V.app b a) (V.app b i) (V.app b k)) ∧
      IU13B1.Large.column V m X x b i) ↔ lookupEntry V a k x := by
  constructor
  · rintro ⟨b,⟨p,q⟩,_,g,w⟩
    rw [map_at g p,← w _ l ne,← w _ t nu] at q
    exact ⟨_,(s.2 _ l).2,_,(s.2 _ t).2,q⟩
  rintro ⟨f,y,z,v,h⟩
  obtain ⟨b,g,u,p⟩ := Emb.change_at (a:=i) s kx
  refine ⟨b,⟨?_,?_⟩,s,g,u⟩
  · simpa only [p r] using (g.2 _ r).2
  rwa [← u _ l ne,← u _ t nu,map_at s y,map_at s v,p r]

theorem testContext.lookup (c : testContext V m X Y U W H)
    (l : V.mem a m) (r : V.mem i m) (t : V.mem k m) (ne : a ≠ i) (nu : k ≠ i)
    (x : V.mem k X) (y : V.mem k Y) (h : slotCount V U W H i k) (b : slotEntry V U W H a i k) :
    rowAssertion V U W H (lookupEntry V a k) (lookupEntry V a k) :=
  (c.existsCol r (c.and h b)).congr
    (fun _ s => slotEntry.read ((c.left _).mp s) l r t ne nu x)
    (fun _ s => slotEntry.read ((c.right _).mp s) l r t ne nu y)

end IU13B2.Dyadic.InternalTree.Loom
