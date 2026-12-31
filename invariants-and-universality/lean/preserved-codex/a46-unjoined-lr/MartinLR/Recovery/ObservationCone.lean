import MartinLR.Recovery.TruePrice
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

def Evidence (E : Real M) (β C τ μ : Real M → Real M) (i : N M) (x z h o : Real M)
    (e w : N M) (D : Real M) :=
  let a := strong (data C i)
  NearFull (Success a β C τ μ i x (join z h) o e) w ∧
  TLe D o ∧ UniformOpen (join x o) D ∧
  (∀ j y, OpenAt D j y ↔ HighCut o e w i j) ∧
  (∀ n, ∃ q, Matching z q ∧ OpenAt D (cp n q) (join x o)) ∧
  ∀ n q, OpenAt D (cp n q) (join x o) → TruePrice E β C a x z h i n w
    (lo q) (lo (hi q)) (hi (hi q))

def Observations (E : Real M) (β C τ μ : Real M → Real M) (i : N M)
    (o : AddressOrder M) (Φ : Real M → M.obj) (U x : Real M) :=
  ∃ z h n j, MarkAt (Blocks LexLE o.Lex) x (join z h) ∧ Triangle.Strip n z ∧ Kept U j h ∧
    EffectivelyClosed x (fun w => Triangle.Strip n (evenPart w) ∧ Kept U j (oddPart w)) ∧
    UniformPrice C i U z j n ∧
    ∀ f, Φ x = degree f → ∃ e w D, Evidence E β C τ μ i x z h f e w D

theorem observation_cone_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (growth : OnCone (Raises (pull M G))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M G) y m (evenPart m))) :
    ∃ H E i g β C τ μ U, ProjectionData (pull M G) o H E i g β C τ μ ∧
      Pieces C i U ∧ OnCone (Observations E β C τ μ i o (pull M G) U) := by
  obtain ⟨H,E,i,g,β,C,τ,μ,U,p,v,y,t⟩ := priced_cone_graph ad dc f growth o c
  refine ⟨H,E,i,g,β,C,τ,μ,U,p,v,y,fun x l => ?_⟩
  obtain ⟨z,h,n,j,m,s,q,u,b,w⟩ := t x l
  refine ⟨z,h,n,j,m,s,q,u,b,fun f d => ?_⟩
  obtain ⟨e,r,a⟩ := w f d
  obtain ⟨D,g₁,g₂,g₃,g₄⟩ := named_observations a
  refine ⟨e,r,D,a,g₁,g₂,g₃,g₄,fun n k h => ?_⟩
  apply true_price ad p (strong_clock p.grid.internal) a
  simpa only [HighCut,lo_cp,hi_cp] using (g₃ _ _).mp h

end MartinLR.Recovery.Hidden
