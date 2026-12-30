import B2InsideExpress
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

variable {A D c E n R₀ : V.obj} {N : SharpTruthFrame V U A}

variable {L : Lexicon V}

theorem lexicon_interpretation (M : Presentation O) (g : Generic O S)
    (A : (extension M g).obj) (L : Lexicon (extension M g)) :
    let E := extension M g
    ∃ B α β T Q H d, marksWithGames M g A (L.pack A) B α β T Q H ∧
      ∀ z, insidePredicate E.mem (sharpMarkedGenericImage M g B) (L.pack A) d z ↔
        sharpLiteralConstructible E A z := by
  intro E
  obtain ⟨B,α,β,T,Q,H,h⟩ := capture_games M g A (L.pack A)
  obtain ⟨_,_,_,_,_,_,_,r⟩ := h.1.data
  obtain ⟨d,w⟩ := literal_inside_image (r.inner g) (r.inside h.1.right)
  exact ⟨B,α,β,T,Q,H,d,h,w⟩

structure preservedInput (M : Presentation O) (g : Generic O S)
    (A γ : (extension M g).obj) (B α β T k : V.obj) (J : V.obj → Prop)
    (Q H : (extension M g).obj) : Prop where
  ord : (extension M g).Ordinal γ
  bounded : (extension M g).sub A γ
  syntaxData : ∃ (L : Lexicon (extension M g)) (d : Formula),
    marksWithGames M g A (L.pack A) B α β T Q H ∧
    ∀ z, insidePredicate (extension M g).mem (sharpMarkedGenericImage M g B) (L.pack A) d z ↔
      sharpLiteralConstructible (extension M g) A z
  source : groundGood V B J
  bound : V.Ordinal k
  image : forcingTail (extension M g) (sharpMarkedGenericImage M g B)
    (checkedTail M g J k) (packetValue M g T) γ
  literal : forcingTail (extension M g) (sharpLiteralConstructible (extension M g) A)
    (checkedTail M g J k) (fun z => z = A) γ

theorem preserve_arbitrary_mark (h : hasMarkedTails V) (M : Presentation O) (g : Generic O S)
    (A γ : (extension M g).obj) (o : (extension M g).Ordinal γ)
    (m : (extension M g).sub A γ) :
    ∃ B α β T k J Q H, preservedInput M g A γ B α β T k J Q H := by
  obtain ⟨L⟩ := lexicon_exists (extension M g)
  obtain ⟨B,α,β,T,Q,H,d,r,w⟩ := lexicon_interpretation M g A L
  obtain ⟨J,k,b,s,f⟩ := r.1.good h o
  exact ⟨B,α,β,T,k,J,Q,H,o,m,⟨L,d,r,w⟩,b,s,f,f.literal r.1.right r.1.left o m d w⟩

theorem preserve_all_sets (h : hasMarkedTails V) (M : Presentation O) (g : Generic O S)
    (x : (extension M g).obj) :
    let E := extension M g
    ∃ a Y R γ f A D t B α β T k J Q H, Marked E a Y R γ f A D t x ∧
      sharpLiteralConstructible E A x ∧ preservedInput M g A γ B α β T k J Q H := by
  intro E
  obtain ⟨a,Y,R,γ,f,A,D,t,l⟩ := encode_root E x
  obtain ⟨B,α,β,T,k,J,Q,H,m⟩ := preserve_arbitrary_mark h M g A γ l.addresses.ord l.bounded
  exact ⟨a,Y,R,γ,f,A,D,t,B,α,β,T,k,J,Q,H,l,(sharp_marked_actual_packet_in l).1,m⟩

end IU13B2.Dyadic.InternalTree.Loom
