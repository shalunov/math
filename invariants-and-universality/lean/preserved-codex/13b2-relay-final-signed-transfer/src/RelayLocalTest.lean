import RelayLocatedValue
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

def realPart (V : ZFCModel.{0}) (H o X : V.obj) :=
  ∀ x, V.mem x H → (V.mem x X ↔ V.sub x o)

def validHere (V : ZFCModel.{0}) (H o z X i : V.obj) :=
  ∃ p, V.mem p H ∧ ∃ a, V.mem a H ∧ ∃ s, V.mem s H ∧ ∃ J, V.mem J H ∧
    i = V.ordered p a ∧ a = V.ordered s J ∧ innerAssignment V H o z X p ∧
    (literalTags V o X s ∧ insideFinite V H o s) ∧
    (V.sub J X ∧ insideFinite V H o J) ∧ Stem V o X s ∧ Covered V p a

theorem ciRealPart (o X : Nat) : codesIn (fun V H r => realPart V H (r o) (r X)) :=
  ciAll (ciIff (ciMem 0 (X+1)) (ciSub 0 (o+1)))

theorem ciValidHere (o z X i : Nat) :
    codesIn (fun V H r => validHere V H (r o) (r z) (r X) (r i)) :=
  (ciSome (ciSome (ciSome (ciSome (ciAnd (ciOrdered (i+4) 3 2) (ciAnd (ciOrdered 2 1 0) (ciAnd
      (ciAssignment (o+4) (z+4) (X+4) 3) (ciAnd (ciAnd (ciLiteral (o+4) (X+4) 1) (ciFinite (o+4) 1))
      (ciAnd (ciAnd (ciSub 0 (X+4)) (ciFinite (o+4) 0)) (ciAnd (ciStem (o+4) (X+4) 1) (ciCovered 3
      2)))))))))))

theorem local_valid (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (u : TripleDomain V U P Q T L) :
    validHere V U V.omega V.empty X z ↔ V.mem z T := by
  have h := r.model
  have tr := h.transitive
  rw [u.points]
  constructor
  · rintro ⟨_,i,_,j,_,m,_,n,rfl,rfl,b,⟨t,d⟩,⟨y,k⟩,v,c⟩
    refine ⟨_,(r.entries _).mpr ((inner_condition i).mp b),_,
      (w _).mpr ⟨j,(stock_pair W _ _).mpr ?_⟩,rfl,c⟩
    exact ⟨(W.stemsets _).mpr ⟨(same_tags W tr r.points m).mp t,(inside_finite h m).mp d⟩,
      (W.handsets _).mpr ⟨fun _ a => ((r.points _).mp (y _ a)).2,(inside_finite h n).mp k⟩,
      (same_stem h r.points m).mp v⟩
  rintro ⟨_,i,_,j,rfl,c⟩
  obtain ⟨s,J,⟨b,g,v⟩,rfl⟩ := split_stock W ((w _).mp j).2
  have d := (r.entries _).mp i
  have y := ((w _).mp j).1
  obtain ⟨m,n⟩ := Fragment.components tr y
  obtain ⟨t,q⟩ := (W.stemsets _).mp b
  obtain ⟨e,k⟩ := (W.handsets _).mp g
  exact ⟨_,d.1,_,y,_,m,_,n,rfl,rfl,(inner_condition d.1).mpr d,
    ⟨(same_tags W tr r.points m).mpr t,(inside_finite h m).mpr q⟩,
    ⟨fun _ a => (r.points _).mpr ⟨tr _ n _ a,e _ a⟩,(inside_finite h n).mpr k⟩,
    (same_stem h r.points m).mpr v,c⟩

end IU13B2.Dyadic.InternalTree.Loom
