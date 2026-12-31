import MartinLR.Recovery.SeparationBills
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

def UniformPrice (C : Real M → Real M) (i : N M) (U z : Real M) (j n : N M) :=
  ∀ r, Triangle.Strip n r → r ≠ z → ∀ t, ∃ d,
    ∀ h, Kept U j h → Later fun a =>
      Charges (data C i) h r z d a t ∧
      ∀ k g, Triangle.Matches z k g →
        Thin (Triangle.SubgraphTrial r k g (EnvelopeBill (data C i) h d a)) t

theorem priced (ad : AD M) (p : ProjectionData Φ o H E i g β C τ μ)
    (v : Pieces C i U) (a : Triangle.Strip n z) (b : MartinLof x z) (j : N M) :
    UniformPrice C i U z j n := by
  intro r s e t
  obtain ⟨L,h⟩ := charges ad p.grid.internal s a b e
  obtain ⟨K,k⟩ := envelope_price ad p.grid.internal s a b e
  let d := plus (plus (plus L t) (plus K t)) (S (S (S j)))
  refine ⟨d,fun y u => ?_⟩
  obtain ⟨c,w⟩ := (v.2 j).2 y u
  have f : FiniteControl (data C i) y := fun d x r => (c d x r).1
  have l : ∀ m, d ≤ m → Controlled (data C i) m y := fun m e => w m (ll (leQ ..) e)
  exact (h t d (ll (leP ..) (leP ..)) y f l).both (k t d (ll (leQ ..) (leP ..)) y f l)

def Priced (C β τ μ : Real M → Real M) (i : N M) (o : AddressOrder M)
    (Φ : Real M → M.obj) (U : Real M) (x : Real M) :=
  ∃ z h n j, MarkAt (Blocks LexLE o.Lex) x (join z h) ∧ Triangle.Strip n z ∧ Kept U j h ∧
    EffectivelyClosed x (fun w => Triangle.Strip n (evenPart w) ∧ Kept U j (oddPart w)) ∧
    UniformPrice C i U z j n ∧
    ∀ f, Φ x = degree f → ∃ e w, NearFull
      (Triangle.Success (strong (data C i)) β C τ μ i x (join z h) f e) w

theorem priced_cone_graph (ad : AD M) (dc : DC M) {G : M.obj} (f : MapsDegrees M G)
    (growth : OnCone (Raises (pull M G))) (o : AddressOrder M)
    (c : FirstJump.Internal.Shifted.Cofinal (fun y =>
      ∃ m, MarkAt (Blocks LexLE o.Lex) y m ∧ Witness (pull M G) y m (evenPart m))) :
    ∃ H E i g β C τ μ U, ProjectionData (pull M G) o H E i g β C τ μ ∧
      Pieces C i U ∧ OnCone (Priced C β τ μ i o (pull M G) U) := by
  obtain ⟨H,E,i,g,β,C,τ,μ,U,p,v,y,t⟩ := recovery_cone_graph ad dc f growth o c
  refine ⟨H,E,i,g,β,C,τ,μ,U,p,v,y,fun x l => ?_⟩
  obtain ⟨z,h,n,j,m,s,q,u,w⟩ := t x l
  exact ⟨z,h,n,j,m,s,q,u,priced ad p v s (vanLambalgen.mp m.1).1 j,w⟩

end MartinLR.Recovery.Hidden
