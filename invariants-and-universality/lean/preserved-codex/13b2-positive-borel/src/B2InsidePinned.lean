import B2InsideTransfer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open StemCode Rise
variable {π A U D H L R Q K Z P F : V.obj}

theorem prepare_mark (M : Presentation O) (g : Generic O S)
    (A γ : (extension M g).obj) (o : (extension M g).Ordinal γ)
    (m : (extension M g).sub A γ) :
    let E := extension M g
    ∃ (L : Lexicon E) (B α β T : V.obj) (Q H : E.obj),
      V.Ordinal β ∧ V.sub B β ∧ marksWithGames M g A (L.pack A) B α β T Q H ∧
      (∃ d, ∀ z, insidePredicate E.mem (sharpMarkedGenericImage M g B) (L.pack A) d z ↔
        sharpLiteralConstructible E A z) ∧
      ∀ J, groundGood V B J → ∃ k, preservedInput M g A γ B α β T k J Q H := by
  intro E
  obtain ⟨L⟩ := lexicon_exists E
  obtain ⟨B,α,β,T,Q,H,d,r,w⟩ := lexicon_interpretation M g A L
  obtain ⟨_,_,_,_,_,_,_,p⟩ := r.1.data
  refine ⟨L,B,α,β,T,Q,H,p.addresses.ord,p.bounded,r,⟨d,w⟩,?_⟩
  intro J j
  obtain ⟨k,s,f⟩ := j.lift p g o
  exact ⟨k,o,m,⟨L,d,r,w⟩,j,s,f,f.literal r.1.right r.1.left o m d w⟩

variable {I J Z₀ : V.obj → Prop}

theorem in_pair_of_trans (h : ∀ x y, I x → V.mem y x → I y) (a : I (V.pair x y)) :
    I x ∧ I y :=
  ⟨h _ _ a ((V.laws.pair_spec _ _ _).mpr (.inl rfl)),
    h _ _ a ((V.laws.pair_spec _ _ _).mpr (.inr rfl))⟩

structure readsStock (V : ZFCModel.{0}) (J : V.obj → Prop) (Q H : V.obj) : Prop where
  cantor : J (C V)
  subsets : ∀ B, V.sub B (C V) → J B
  games : ∀ R, V.sub R Q → J R
  matrices : ∀ W, V.sub W H → J W
  reals : ∀ x, V.mem x (C V) → J x

theorem stock_parts (h : ∀ x y, J x → V.mem y x → J y) (m : J (matrixStock V Q H)) :
    readsStock V J Q H := by
  obtain ⟨l,r⟩ := in_pair_of_trans h m
  obtain ⟨a,b⟩ := in_pair_of_trans h l
  obtain ⟨c,d⟩ := in_pair_of_trans h r
  have p {x} (u : J (V.power x)) := fun y (s : V.sub y x) =>
    h _ _ u ((V.laws.power_spec _ _).mpr s)
  exact ⟨a,p b,p c,p d,fun _ => h _ _ a⟩

end IU13B2.Dyadic.InternalTree.Loom
