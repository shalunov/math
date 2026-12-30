import B2OwnReplyReturn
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

variable {a₁ : localMove V δ W H κ ℓ θ R Y j A} {G₁ W₁ : V.obj}


/-- The uniform positive test uses no truth set for the surrounding
    carrier. Only one fixed formula is tested at arbitrary arguments. -/
def lowerBends (V : ZFCModel.{0}) (B : V.obj) (t : Nat → V.obj) (α X δ μ o c : V.obj) :=
  ∀ σ, V.mem σ δ → widthGuard V B o σ →
  ∀ ρ, V.mem ρ δ → V.mem σ ρ → widthGuard V B o ρ →
  ∀ w, V.mem w σ → V.mem μ w → widthGuard V B o w →
  ∀ χ, V.mem χ w →
  ∀ A, V.mem A B → stageLevel V B σ A →
  ∀ E, V.mem E B → stageLevel V B ρ E →
  ∀ D, V.mem D B → stageLevel V B μ D →
  ∀ C, V.mem C B → stageLevel V B χ C →
  ∀ z, V.mem z B → V.Map z o C → rawLower V B t α X δ z →
  ∀ Y, V.mem Y A →
    (∀ y, V.mem y B → V.Map y o D → rawLower V B t α X δ y → V.atPair Y c y) →
    testedOffer V E o A μ w Y c z

theorem lowerBends.ticket (V : ZFCModel.{0}) (e : Nat → Nat) (a x d m o c : Nat) :
    relativeTicket V (fun B s => lowerBends V B (s ∘ e) (s a) (s x) (s d) (s m) (s o) (s c)) := by
  unfold lowerBends
  repeat' first | apply testedOffer.bounded | apply stageLevel.ticket | apply widthGuard.ticket |
    apply relativeTicket.mem | apply relativeTicket.map | apply relativeTicket.imp |
    apply relativeTicket.atPair | apply relativeTicket.inside | apply relativeTicket.each
  · exact rawLower.ticket V (fun i => e i + 9) (a+9) (x+9) (d+9) 0
  exact rawLower.ticket V (fun i => e i + 11) (a+11) (x+11) (d+11) 0

def lowerBendCode (G : SharpEMDecoder V) (q : V.obj) :=
  V.mem q G.C ∧ ∀ {U E D H κ X δ α N z c},
    sharpEMTicketFrame V V.empty U G.C E D →
    V.isTrans U → V.mem V.empty U → replyReads G H δ X κ α U D N →
    V.Map z V.omega (V.app H κ) → bendArgs V z c →
    (V.atPair N q z ↔ lowerBends V U (sharpTag V) α X δ κ V.omega c)

theorem lowerBendCode.existsCode (G : SharpEMDecoder V) : ∃ q, lowerBendCode G q := by
  obtain ⟨φ,h⟩ := lowerBends.ticket V (fun i => i+6) 0 1 2 3 4 5
  obtain ⟨c,m,s⟩ := columnRead.bind G φ (fun i => sharpTag V (i+1))
    (fun _ => emCompiler_sharp_tag_natural _ _)
  refine ⟨c,m,?_⟩
  intro U E D H κ X δ α N z h₀ fr tr e r k args
  obtain ⟨a,b,y,f,_,_,_,u,v,w,mf,d,t⟩ := r c z m k
  have test (g) (mg : V.Map g V.omega U) (p : sharpAssignmentPush V f g V.empty) :
      sharpClassSat V.mem (fun z => V.mem z U) (fun j => V.app g (sharpTag V (j+1))) φ ↔
        lowerBends V U (sharpTag V) α X δ κ V.omega h₀ := by
    rw [h U tr _ (fun _ => (mg.2 _ (emCompiler_sharp_tag_natural V _)).1)]
    have h₁ : V.atPair f (sharpTag V 0) α := by rw [sharpTag]; exact d.1
    have h₂ : V.atPair y (sharpTag V 0) X := by rw [sharpTag]; exact w.1
    have h₃ : V.atPair b (sharpTag V 0) δ := by rw [sharpTag]; exact v.1
    have key {i : Nat} {x : V.obj} (a : V.atPair z (sharpTag V i) x) :
        V.app g (sharpTag V (i+5)) = x :=
      map_at mg (playSlot.shift p (playSlot.shift d (playSlot.shift w
        (playSlot.shift v (playSlot.shift u a)))))
    have h₄ : V.atPair a (sharpTag V 0) κ := by rw [sharpTag]; exact u.1
    have eq : ((fun x => V.app g (sharpTag V (x+1))) ∘ fun i => i+6) = sharpTag V :=
      funext fun i => key (args.2.2 i)
    dsimp only
    rw [map_at mg (playSlot.shift p h₁),map_at mg (playSlot.shift p (playSlot.shift d h₂)),
      map_at mg (playSlot.shift p (playSlot.shift d (playSlot.shift w h₃))),
      map_at mg (playSlot.shift p (playSlot.shift d (playSlot.shift w (playSlot.shift v h₄)))),
      key args.1,key args.2.1,eq]
  rw [t,s fr tr e mf]
  refine ⟨fun p => ?_,fun p g mg w => (test g mg w).mpr p⟩
  obtain ⟨g,mg,hg⟩ := sharp_assignment_push_exists e mf
  exact (test _ mg hg).mp (p _ mg hg)

end IU13B2.Dyadic.InternalTree.Loom
