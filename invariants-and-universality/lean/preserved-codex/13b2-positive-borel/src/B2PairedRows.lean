import B2LocalFrame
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

variable {b' : V.obj}

def playRows (V : ZFCModel.{0}) (K A B j i b b' : V.obj) :=
  ∃ T U D U' D', playRow V K A B j b U D T ∧ playRow V K A B i b' U' D' T

def matchTruth (V : ZFCModel.{0}) (K B j i U D U' D' : V.obj) :=
  ∀ c z, V.mem c K → V.Map z V.omega B →
    ∃ f g, V.Map f V.omega U ∧ V.Map g V.omega U' ∧
      sharpAssignmentPush V z f j ∧ sharpAssignmentPush V z g i ∧
      (V.atPair D c f ↔ V.atPair D' c g)

theorem playRows.read (r : playRows V K A B j i b b')
    (p : ∀ z, V.mem z A ↔ V.Map z V.omega B) :
    ∃ T U D U' D', playRow V K A B j b U D T ∧ playRow V K A B i b' U' D' T ∧
      matchTruth V K B j i U D U' D' := by
  obtain ⟨T,U,D,U',D',a,h⟩ := r
  refine ⟨T,U,D,U',D',a,h,?_⟩
  intro c z k m
  obtain ⟨f,u,fz,d⟩ := a.expose k ((p z).mpr m) m
  obtain ⟨g,v,gz,d'⟩ := h.expose k ((p z).mpr m) m
  exact ⟨f,g,u,v,fz,gz,d.symm.trans d'⟩

theorem playRows.build (h : levels V γ H)
    (l : rankTape V V.omega V.empty K A j b T) (o : V.Ordinal b)
    (m : V.mem j b) (r : rankTape V V.omega V.empty K A i b' T)
    (q : V.Ordinal b') (v : V.mem i b') (x : V.mem γ j) (y : V.mem γ i) :
    playRows V K A (V.app H γ) j i b b' := by
  obtain ⟨U,D,a⟩ := l.frame o m h x
  obtain ⟨U',D',a'⟩ := r.frame q v h y
  exact ⟨T,U,D,U',D',a,a'⟩


end IU13B2.Dyadic.InternalTree.Loom
