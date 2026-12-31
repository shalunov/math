import Directed.Almost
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


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

variable {g : Arithmetic M} {D₀ : Design M}

variable {L : Real M → Fn M} {T₀ : Fn M → Fn M}

/-- The a.e. marginal statement consumed by the conditional-law proofs.
The degree equality and the pullback assertion permit distinct exceptional
sets. No extension of the bit conversion to a homeomorphism is used. -/
def Fair (u : N M) (Y : Real M → Real M) :=
  AE (fun Z => degree (Y Z) = degree (Program.readout (Y Z) u)) ∧
  ∀ F, AE F → AE (fun Z => F (Program.readout (Y Z) u))

variable {Y₁ Y₂ : Real M → Real M}

theorem Fair.old (e : Marginal n Y₁) : Fair n Y₁ :=
  ⟨e.1,fun _ h => e.pull h⟩

theorem Fair.replace (e : Fair n Y₁) (w : AE (fun Z => Y₂ Z = Y₁ Z)) : Fair n Y₂ := by
  constructor
  · exact (w.both e.1).mono fun _ p => by rw [p.1];exact p.2
  intro F v
  exact (w.both (e.2 F v)).mono fun _ p => by rw [p.1];exact p.2

theorem Fair.stable (e : Fair n Y₁) (g : DegreeMap J) (h : StableLabel J B) :
    AE (fun Z => J (join B (Y₁ Z)) = J B) :=
  (e.1.both (e.2 _ h)).mono fun _ p => (g.2.2 _ _ (join_congr B p.1)).trans p.2

theorem Fair.pull {F : Real M → Prop} (e : Fair n Y₁) (w : AE F) :
    AE (fun Z => F (Program.readout (Y₁ Z) n)) := e.2 F w

def FairSides (d : Design M) (B R : Real M) :=
  (∀ i, Fair d.unroll (fun Z => perm (d.seed B R Z).label (d.seed B R Z).chart i)) ∧
  (∀ j, Fair d.unroll (fun Z => perm (d.seed B R Z).label (d.right (d.seed B R Z)) j))

theorem turn_name (a : Inside r₀) (b : Inside x₀) (g : Arithmetic M) (i : N M) :
    name g.project (turn g r₀ i x₀) = perm (name g.project r₀) (name g.project x₀) i := by
  rw [turn_eq a,spin_name g.projectPC b]

theorem Transport.fair (ad : AD M) (t : Transport g T₀) (d : DrawD L)
    (l : ∀ X, Range g (L X)) (s : ∀ n k, Nonempty (Packing g L n k))
    (h : AE (fun Z => Encoding g D₀ Z (L Z))) :
    Fair D₀.unroll (fun Z => name g.project (T₀ (L Z))) := by
  let f := fun x => name g.project x
  let y := fun x => Program.readout (f x) D₀.unroll
  constructor
  · apply t.ae (F:=fun x => degree (f x) = degree (y x)) ad d l s
    apply h.mono
    rintro Z ⟨_,_,a,b⟩
    change degree (name _ _) = degree (Program.readout (name _ _) _)
    rw [Program.readout_exact b]
    exact (degree_eq _ _).mpr ⟨implement_le a,implement_le b⟩
  intro F e
  apply t.ae (F:=fun x => F (y x)) ad d l s
  apply (h.both e).mono
  rintro Z ⟨⟨_,_,_,b⟩,p⟩
  change F (Program.readout (name _ _) _)
  rwa [Program.readout_exact b]

theorem sides (ad : AD M) (d : DrawD L) (l : ∀ X, Range g (L X))
    (s : ∀ n k, Nonempty (Packing g L n k)) (f : Programs g D₀)
    (e : Encoding g D₀ R r₀) (h : AE (fun Z => Encoding g D₀ Z (L Z))) (B : Real M) :
    FairSides D₀ B R := by
  obtain ⟨a,u,p,_⟩ := e
  constructor
  · intro i
    apply ((left_transport a g i).fair ad d l s h).replace
    apply h.mono
    rintro Z ⟨b,_,q,_⟩
    simp only [Design.seed,Program.readout_exact p,Program.readout_exact q,turn_name a b]
  intro j
  apply ((right_transport a u B j).fair ad d l s h).replace
  apply h.mono
  rintro Z ⟨b,v,q,_⟩
  have t := Program.readout_exact (f.mult B _ _ a b u v)
  have w : D₀.seed B R Z = seedOf g B r₀ (L Z) := by
    unfold Design.seed
    rw [Program.readout_exact p,Program.readout_exact q]; rfl
  rw [w,Design.right,t,other,turn_name a (translated_in g B a b)]
  rfl

end Product

end Directed
