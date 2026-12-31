import Directed.DualDistribution
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000

namespace Observation
variable {F : Obs M} {μ : Real M → Real M → Real M} {w₀ : Fn M}
variable {E E₁ E₂ : Real M → Prop} {L : N M → Real M → Prop}
open FirstJump.Internal.Estimates
set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

open Reading Predictor
variable {σ : Real M → Real M} {D₀ : FullClass M}
variable {K G₀ I I₀ : M.obj} {v v₀ : Γ → M.obj}

namespace Game
variable {a₀ b₀ : Γ → Fn M} {r : Γ → N M}
open scoped FirstJump.Transfer.Internal MartinLR.Grid
open MartinLR.Grid RR.Internal.Cubical
open FirstJump.Transfer.Internal (plus_eq)
variable {a₁ b₁ c₁ d₁ u v w₁ : N M} {f₁ g₁ : Fn M} {U₀ : N M → Prop}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4900

def interrupt (t k m : N M) (f : Fn M) (x : Real M) :=
  ¬Shift.panel t (allocation k m f x)

theorem interruptR (t k m : N M) (h : Inside f) : Region M (interrupt t k m f) :=
  fun x => (panelD (Num.const _) (allocationD (Num.const _) (Num.const _) (FnV.fixed h) x)).neg

theorem interruptL (t k m : N M) (f : Fn M) : Local m (interrupt t k m f) := by
  intro X Y e
  unfold interrupt
  rw [allocationL _ _ _ _ _ e]
  exact id

theorem ticket_level (h : Inside f) (v : sigma (pow k) f ≤ pow m)
    (a : i < pow k) (b : j < fee f k t i) :
    plus (sigma i f) j < pow m ∧ j < f i ∧ ¬Shift.panel t (atom k i) := by
  unfold fee at b
  split at b
  · exact (lt0 _ b).elim
  rename_i e
  have w := Binary.running h (Sle.mpr a)
  rw [sigmaS h] at w
  exact ⟨tll (strictR _ b) (ll w v),b,e⟩

theorem interrupt_count (h : Inside f) (v : sigma (pow k) f ≤ pow m) (t : N M) :
    sigma (pow k) (fee f k t) ≤ size (interrupt t k m f) m := by
  let R := fun i j => j < fee f k t i
  have a := fee_in h k t
  have r : SeqDef M R := fun i j => j.lt ((FnV.fixed a).call i)
  have b := pile_card (n:=pow k) r a (fun _ _ => segment_card _)
  let g := fun z => Product.binaryWord m (plus (sigma (lo z) f) (hi z))
  let i := Num.norm (V.root M)
  have d : Inside g := graph_exists (Product.binaryWordD _ ((sigmaD i.lo (FnV.fixed h)).add i.hi))
  apply b.le (size_card (interruptR t k m h) m) d
  · rintro _ ⟨u,w,l,p,rfl⟩
    simp only [g,lo_cp,hi_cp]
    obtain ⟨e,c,q⟩ := ticket_level h v l p
    obtain ⟨⟨x,y⟩,z⟩ := Product.binary_spec e
    refine ⟨x,y,?_⟩
    rw [y,number_cyl] at z
    rw [interrupt,allocation,z,place_hit h l c]
    exact q
  rintro _ _ ⟨u,w,l,p,rfl⟩ ⟨z,t₀,b,r,rfl⟩ e
  obtain ⟨e₁,w₁,_⟩ := ticket_level h v l p
  obtain ⟨e₂,w₂,_⟩ := ticket_level h v b r
  simp only [g,lo_cp,hi_cp] at e
  have c := (Product.binary_spec e₁).2.symm.trans
    ((congrArg (number m) e).trans (Product.binary_spec e₂).2)
  have y := congrArg (place k f) c
  rw [place_hit h l w₁,place_hit h b w₂] at y
  subst z
  rw [cancel c]

end Game

end Observation

end Directed
