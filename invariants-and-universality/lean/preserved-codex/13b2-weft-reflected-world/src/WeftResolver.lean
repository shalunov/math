import WeftSelection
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

open SyntaxAll
variable {O : IU11121.Forcing.Order V.toSets} {M : Presentation O}
variable {φ : Formula}

def resolver (V : ZFCModel.{0}) (φ : Formula) (P L x N : V.obj) :=
  (∀ i, V.mem i N → ∃ b p, i = V.ordered b p) ∧
    ∀ w p, V.mem p P → offers V φ L x p w → canOffer V φ L x p N

theorem dResolver (V : ZFCModel.{0}) (φ : Formula) (P L x N : Nat) :
    V.D (fun s => resolver V φ (s P) (s L) (s x) (s N)) := by
  unfold resolver
  repeat first | apply dOffer | apply dCanOffer | apply D.atom | apply D.orderedEq |
    apply D.both | apply D.every | apply D.some | apply D.imp

theorem resolver_exists [Countable V.obj] (M : Presentation O)
    (f : SilverLanguage.Formula (Fin 2)) (x : V.obj) :
    ∃ N, resolver V (silverReversed f) M.carrier M.edges x N := by
  obtain ⟨N,t,h⟩ := uniform_choice M f x
  refine ⟨N,t,?_⟩
  intro w p m e
  obtain ⟨G,g,i⟩ := generate O ((M.valid _).mp m)
  have u := (h g).mp ⟨_,(silver_reversed M g f x w).mpr ⟨p,i,e⟩⟩
  obtain ⟨q,l,k⟩ := (silver_reversed M g f x N).mp u
  obtain ⟨a,_,s,b⟩ := g.directed _ i _ l
  exact ⟨a,(M.edge _ _).mpr s,offer_mono (M := M) k b⟩

theorem resolver_value (M : Presentation O) (g : Generic O G)
    (f : SilverLanguage.Formula (Fin 2)) (a : resolver V (silverReversed f) M.carrier M.edges x N) :
    (∃ b, silverAt (extension M g) f (g.name x) b) ↔ silverAt (extension M g) f (g.name x) (g.name N) := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨y,b⟩
  obtain ⟨w,rfl⟩ := as_name g y
  obtain ⟨p,i,h⟩ := (silver_reversed M g f x w).mp b
  apply (silver_reversed M g f x N).mpr
  apply (satisfaction M g _ _).mp
  apply (g.truth _ _).mpr
  apply g.meet_below i (g.decide _ _)
  intro q l
  obtain ⟨z,d,k⟩ := a.2 w q ((M.valid _).mpr l.1) (offer_mono (M := M) h l)
  have t := (M.edge _ _).mp d
  exact ⟨z,t,(interpret_iff M _ _ t.1).mp k⟩

end IU13B2.Dyadic.InternalTree.Loom
