import B2OfferLate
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

variable {G : SharpEMDecoder V} {a₀ : actualAlphabet V δ}

theorem lawfulWidth.system (s : lawfulWidth V V.omega δ Z κ) (a : actualAlphabet V δ)
    (h : Inaccessible V δ) (u : V.sub Z (V.app a.H δ))
    (m : lengthRead V δ (V.app a.H δ) d) (o : V.Ordinal θ) (e : V.mem δ θ) :
    ∃ L, moveSystem a Z κ θ d L := by
  obtain ⟨k,c,_,p⟩ := lawfulWidth.iff.mp s
  obtain ⟨d₀,l,t⟩ := joinMaps a.rankMap m.1
  have v := strong_issuers a.levelsOk h u k c o e p
  obtain ⟨R,r⟩ := issueRule.exists h a.levelsOk u k c o e m
  refine ⟨R,m,h,k,c,r,?_⟩
  intro A y f n
  obtain ⟨D,q⟩ := a.stock h u k c o e y f n
  refine highStock.lift a m l t ⟨D,?_,q⟩
  intro i xi
  obtain ⟨ℓ,x,y₀,z₀⟩ := two_below h k xi
  obtain ⟨R',Y,j,code⟩ := v.2.2 ℓ z₀ x
  obtain ⟨move⟩ := choose_local_move (issuerCode.read h a.levelsOk k c x z₀ o e y n code) f
  obtain ⟨j',b₀,z⟩ := a.onto move.issue.record move.table
  refine ⟨j',b₀,(q _).mpr ⟨b₀,ℓ,R',Y,j,move,z⟩,?_⟩
  rwa [t _ b₀,z,m.local move]

def chosenStretch (G : SharpEMDecoder V) (a : actualAlphabet V δ) (d X U D Z κ : V.obj) :=
  ∃ F R, V.mem R (V.app a.H δ) ∧ readsType G δ a.H X U D κ R ∧
    ∀ θ, V.Ordinal θ → V.mem δ θ → ∃ L P I, moveSystem a Z κ θ d L ∧
      issuerRun a d L P I ∧ readsRun G a X U D Z κ θ F R P I

theorem lawfulWidth.stretch (s : lawfulWidth V V.omega δ Z κ)
    (l : lengthRead V δ (V.app a₀.H δ) d)
    (q : typeDiagram G δ a₀.H X U D H) (z : jointMark V δ a₀.H H a₀.ρ Z) :
    chosenStretch G a₀ d X U D Z κ := by
  obtain ⟨R,y,c,_⟩ := q.local_type s.1
  obtain ⟨F,v⟩ := typeStage.make q.large q.stages s.1 a₀.rankMap c y
  refine ⟨F,R,y,q.reads s.1 (fun _ _ _ _ =>
    (c.2 _ _).trans ⟨And.right,fun a => ⟨.inr rfl,a⟩⟩),?_⟩
  intro θ o e
  obtain ⟨L,m⟩ := s.system a₀ q.large z.small l o e
  obtain ⟨P,I,r,_⟩ := m.starts
  exact ⟨L,P,I,m,r,r.types m q z v⟩


end IU13B2.Dyadic.InternalTree.Loom
