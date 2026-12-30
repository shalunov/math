import B2EntryPositions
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

def entrySymbol (G : SharpEMDecoder V) (c : V.obj) :=
  V.mem c G.C ∧ ∀ {U E D L}, sharpEMTicketFrame V V.empty U G.C E D →
    V.isTrans U → V.mem V.empty U → V.Map L V.omega U →
    (V.atPair D c L ↔ ∀ R, V.Map R V.omega U → sharpAssignmentPush V L R V.empty →
      playEntry.sat V (fun j => V.app R (playSlot V j)))

theorem entrySymbol.make (G : SharpEMDecoder V) : ∃ c, entrySymbol G c := by
  obtain ⟨c,m,s⟩ := columnRead.bind G playEntry.compile (playSlot V)
    (fun _ => emCompiler_sharp_tag_natural _ _)
  refine ⟨c,m,?_⟩
  intro U E D L e t y l
  rw [s e t y l]
  have u R (r : V.Map R V.omega U) :=
    playEntry.absolute (fun z => V.mem z U) (fun _ _ a b => t _ a _ b)
      (fun j => V.app R (playSlot V j))
      (fun j => (r.2 _ (emCompiler_sharp_tag_natural _ _)).1)
  exact ⟨fun p R r h => (u R r).mp (p R r h),fun p R r h => (u R r).mpr (p R r h)⟩

theorem entrySymbol.read (s : entrySymbol G c)
    (e : sharpEMTicketFrame V V.empty U G.C E D) (t : V.isTrans U) (v : V.mem V.empty U)
    (q : replyReads G W δ (V.ordered X f) κ β U D N)
    (m : V.Map z V.omega (V.app W κ)) (a₀ : entryArgs V z n a b) :
    V.atPair N c z ↔ V.mem (V.ordered n (V.ordered a (V.ordered b f))) X := by
  obtain ⟨F,H,Y,L,_,_,_,k,d,x,l,u,p⟩ := q c z s.1 m
  have read R (r : V.Map R V.omega U) (h : sharpAssignmentPush V L R V.empty) :
      playEntry.sat V (fun j => V.app R (playSlot V j)) ↔
        V.mem (V.ordered n (V.ordered a (V.ordered b f))) X := by
    obtain ⟨y,i,g,b'⟩ := a₀.read k d x u h r
    rw [playEntry.test _ y]
    rw [i,g,b']
  rw [p,s.2 e t v l]
  refine ⟨fun h => ?_,fun i R r j => (read R r j).mpr i⟩
  obtain ⟨R,r,j⟩ := sharp_assignment_push_exists v l
  exact (read R r j).mp (h _ r j)


end IU13B2.Dyadic.InternalTree.Loom
