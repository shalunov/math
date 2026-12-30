import B2RowProjection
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

variable {G : SharpEMDecoder V}

def namedClipping (G : SharpEMDecoder V) (W δ X B T κ N : V.obj) :=
  ∀ c z, V.atPair N c z ↔ V.mem c G.C ∧ V.Map z V.omega (V.app W κ) ∧
    typeTrial V V.omega V.empty B T δ X κ c z

theorem typeDiagram.clip (t : typeDiagram G δ W X U D Y)
    (k : V.mem κ δ) (B T : V.obj) :
    ∃ N, V.mem N (V.app W δ) ∧ namedClipping G W δ X B T κ N := by
  obtain ⟨P,q⟩ := t.box k
  obtain ⟨N,n⟩ := V.cut P
    (push V.omega (push V.empty (push B (push T (push δ (push X
      (push κ (push G.C (V.env (V.app W κ))))))))))
    (fun s => ∃ c z, s 0 = V.ordered c z ∧ V.mem c (s 8) ∧ V.Map z (s 1) (s 9) ∧
      typeTrial V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) c z)
    (by unfold typeTrial; sets16410)
  change ∀ a, V.mem a N ↔ V.mem a P ∧ ∃ c z, a = V.ordered c z ∧
    V.mem c G.C ∧ V.Map z V.omega (V.app W κ) ∧
    typeTrial V V.omega V.empty B T δ X κ c z at n
  refine ⟨N,rank_subset_mem t.stages q.small (fun _ h => ((n _).mp h).1),?_⟩
  intro c z
  constructor
  · intro y
    obtain ⟨_,_,_,e,v⟩ := (n _).mp y
    obtain ⟨rfl,rfl⟩ := ordered_inj e
    exact v
  exact fun u => (n _).mpr ⟨q.cells c z κ (.inr rfl) u.1 u.2.1,_,_,rfl,u⟩

def namedReads (G : SharpEMDecoder V) (W δ X κ j i U D U' D' N : V.obj) :=
  ∀ c z, V.mem c G.C → V.Map z V.omega (V.app W κ) →
    ∃ f h y l r, V.Map f V.omega U ∧ V.Map h V.omega U ∧ V.Map y V.omega U ∧
      V.Map f V.omega U' ∧ V.Map h V.omega U' ∧ V.Map y V.omega U' ∧
      sharpAssignmentPush V z f κ ∧ sharpAssignmentPush V f h δ ∧
      sharpAssignmentPush V h y X ∧ V.Map l V.omega U ∧ V.Map r V.omega U' ∧
      sharpAssignmentPush V y l j ∧ sharpAssignmentPush V y r i ∧
      (V.atPair N c z ↔ V.atPair D c l) ∧ (V.atPair N c z ↔ V.atPair D' c r)


end IU13B2.Dyadic.InternalTree.Loom
