import B2FixedTreeDiagram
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

/-- Exact preimage of a member of the source, including all partial
    coordinates and their nonstandard indices. -/
def fixedFiber (V : ZFCModel.{0}) (D g Q B : V.obj) :=
  ∀ x, V.mem x D → (V.mem x B ↔ ∃ y, V.mem y Q ∧ V.atPair g x y)

theorem fixedFiber.image (h : fixedFiber V D f Q B) (e : Elementary V X Y j)
    (tx : V.isTrans X) (ty : V.isTrans Y) (d : V.mem D X)
    (fx : V.mem f X) (qx : V.mem Q X) (b : V.mem B X) :
    fixedFiber V (V.app j D) (V.app j f) (V.app j Q) (V.app j B) := by
  have u : relativeTicket V (fun _ s => fixedFiber V (s 0) (s 1) (s 2) (s 3)) := by
    unfold fixedFiber
    apply relativeTicket.inside
    apply relativeTicket.iff
    · apply relativeTicket.mem
    apply relativeTicket.hit
    apply relativeTicket.atPair
  let s := push D (push f (push Q (fun _ => B)))
  have ok : ∀ i, V.mem (s i) X := by
    rintro (_|_|_|i)
    · exact d
    · exact fx
    · exact qx
    exact b
  exact (u.move (s:=s) e tx ty 4 d (fun i _ => ok i)).mp h

theorem fixedFiber.cut (m : V.Map f D A) (Q : V.obj) :
    ∃ B g, V.sub B D ∧ fixedFiber V D f Q B ∧ V.Map g B Q ∧
      ∀ x, V.mem x B → V.app g x = V.app f x := by
  obtain ⟨B,t⟩ := V.cut D (push f (V.env Q))
    (fun s => ∃ y, V.mem y (s 2) ∧ V.atPair (s 1) (s 0) y) (by sets16410)
  change ∀ x, V.mem x B ↔ V.mem x D ∧ ∃ y, V.mem y Q ∧ V.atPair f x y at t
  have u : V.sub B D := fun _ w => ((t _).mp w).1
  obtain ⟨g,p,h⟩ := chartRestrict m u (fun _ w => w)
  refine ⟨_,_,u,fun x z => ⟨fun l => ((t _).mp l).2,fun l => (t _).mpr ⟨z,l⟩⟩,
    ⟨p.1,?_⟩,h⟩
  intro x w
  obtain ⟨_,y,v,e⟩ := (t _).mp w
  refine ⟨?_,(p.2 _ w).2⟩
  rwa [h x w,map_at m e]

end IU13B2.Dyadic.InternalTree.Loom
