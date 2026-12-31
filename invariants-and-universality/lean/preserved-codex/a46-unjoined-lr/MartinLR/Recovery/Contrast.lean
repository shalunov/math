import MartinLR.Recovery.ObservationCone
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open FirstJump Signed
open FirstJump.Coding.Internal (Clock vd Later)
variable {Φ : Real M → M.obj} {E : Real M} {H : Real M → Prop} {o : AddressOrder M}
variable {g β C τ μ : Real M → Real M}

open Triangle
variable {h D f : Real M} {e l p : N M}

/-- For each wrong first row and every retained hidden section, the
high name has matching witnesses at arbitrarily late levels on which
both the starting and later signed trial events have the required price.
The section can affect the level but cannot affect the loss budget. -/
theorem contrast (a : UniformPrice C i U z j l)
    (b : Evidence E β C τ μ i x z h f e w D)
    (d : Triangle.Strip l r) (u : r ≠ z) (p : N M) :
    ∃ t, ∀ s, Kept U j s → Later fun n =>
      ∃ k m L, Triangle.Matches z k (Triangle.table m L) ∧
        High f e (lo (lo i)) n w (hi i) k m L ∧
        TruePrice E β C (strong (data C i)) x z h i n w k m L ∧
        Thin (SubgraphTrial r k (Triangle.table m L) (EarlyBill (data C i) t s n)) (S p) ∧
        (∀ q, Thin (SubgraphTrial r k (Triangle.table m L)
          (DeltaBill (data C i) s (plus t q))) (plus (S p) (S q))) ∧
        Thin (SubgraphTrial r k (Triangle.table m L) (EnvelopeBill (data C i) s t n)) p := by
  obtain ⟨t,v⟩ := a r d u p
  obtain ⟨_,_,_,code,hi₀,good⟩ := b
  refine ⟨t,fun y g => (v y g).map ?_⟩
  intro n c
  obtain ⟨q,m,k⟩ := hi₀ n
  obtain ⟨b₀,b₁⟩ := c.1 _ _ m
  refine ⟨_,_,_,m,?_,good n q k,b₀,b₁,c.2 _ _ m⟩
  simpa only [HighCut,lo_cp,hi_cp] using (code _ _).mp k

end MartinLR.Recovery.Hidden
