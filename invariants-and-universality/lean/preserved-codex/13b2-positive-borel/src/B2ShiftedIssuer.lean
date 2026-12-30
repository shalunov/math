import B2NominalWidthGate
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

/-- A selected old critical point issues an actual short edge above
    any prescribed fresh width. Both the short and long images clear
    the new width. -/
theorem lawfulWidth.shift (s : lawfulWidth V V.omega δ Z κ)
    (l : Inaccessible V δ) (v : levels V δ W) (b : V.sub Z (V.app W δ))
    (y : V.mem A (V.app W δ)) (m : V.isTrans A) (p : V.mem κ A)
    (u : V.mem κ μ) (x : V.mem μ δ) (o : V.Ordinal θ) (t : V.mem δ θ) :
    ∃ ℓ R Y j, ∃ a : localMove V δ W Z κ ℓ θ R Y j A,
      V.mem μ ℓ ∧ V.mem μ (V.app a.f κ) ∧ V.mem μ (V.app j κ) := by
  obtain ⟨k,c,_,w⟩ := lawfulWidth.iff.mp s
  have g := strong_issuers v l b k c o t w
  have e := inaccessible_no_last_rank l _ x
  have z := below_top u
  obtain ⟨R,Y,j,h⟩ := g.2.2 _ e z
  obtain ⟨a⟩ := choose_local_move (issuerCode.read l v k c z e o t y ⟨_,p⟩ h) m
  have f := a.jumps p
  have i := at_top V μ
  exact ⟨_,_,_,_,a,i,f.2.1 _ i,(f.2.2.2 _ p _ i).mp (f.2.1 _ i)⟩

theorem freshRecord.issuedAbove
    (rc : freshRecord G a₀ d c X τ W A f n u v β κ N)
    (u₀ : V.mem κ μ) (u₁ : V.mem μ δ) (o : V.Ordinal θ) (q : V.mem δ θ) :
    ∃ H' Z F R' ℓ R Y j, ∃ m : localMove V δ a₀.H Z κ ℓ θ R Y j F,
      (∃ T U D H U' D', minusPair G a₀.H δ (V.ordered X f) τ W A β T U D H U' D' H' ∧
        namedClipping G a₀.H δ (V.ordered X f) (V.app W τ) T κ N) ∧
      jointMark V δ a₀.H H' a₀.ρ Z ∧ typeStage V δ a₀.H H' a₀.ρ κ F R' ∧
      V.mem μ ℓ ∧ V.mem μ (V.app m.f κ) ∧ V.mem μ (V.app j κ) ∧
      (∀ x, V.mem (V.ordered μ x) (V.app a₀.H ℓ) →
        (V.atPair (V.app j R') μ x ↔ V.atPair H' μ x)) := by
  obtain ⟨T,U,D,H,U',D',H',Z,_,pair,z,s,clip,_⟩ := rc
  have t := pair.2.2.2.2.2.2
  obtain ⟨R',r,w,_⟩ := t.local_type s.1
  obtain ⟨F,y⟩ := typeStage.make t.large t.stages s.1 a₀.rankMap w r
  obtain ⟨ℓ,R,Y,j,m,a,b₁,b₂⟩ := s.shift t.large t.stages z.small y.small y.trans y.crit u₀ u₁ o q
  refine ⟨H',Z,F,R',ℓ,R,Y,j,m,⟨T,U,D,H,U',D',pair,clip⟩,z,y,a,b₁,b₂,?_⟩
  have zero := (ord_mem t.large.1.1 s.1).1 _ s.2.1 _ V.laws.infinity.1.1
  exact fun x b₃ => tagged_column m.issuer z.small (fun _ h => ((t.tape _).mp h).1) zero z.left w a b₃


end IU13B2.Dyadic.InternalTree.Loom
