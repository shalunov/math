import WeftFamily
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

def supplies (V : ZFCModel.{0}) (φ : Formula) (P L : V.obj) :=
  ∀ x p, V.mem p P → ∃ w, canOffer V φ L x p w

theorem dSupplies (V : ZFCModel.{0}) (φ : Formula) (P L : Nat) :
    V.D (fun s => supplies V φ (s P) (s L)) := by
  unfold supplies
  repeat first | apply dCanOffer | apply D.atom | apply D.every | apply D.some | apply D.imp

theorem supplies_at (M : Presentation O) (g : Generic O G)
    (f : SilverLanguage.Formula (Fin 2))
    (a : supplies V (silverReversed f) M.carrier M.edges) :
    silverHolds (extension M g) (silverEvery f) := by
  apply (silver_every _ _).mpr
  intro y
  obtain ⟨x,rfl⟩ := as_name g y
  let φ := silverReversed f
  obtain ⟨Y,b⟩ := V.cut M.carrier (push M.edges (V.env x))
    (fun s => ∃ w, offers V φ (s 1) (s 2) (s 0) w)
    (by apply D.some; exact dOffer V φ 2 3 1 0)
  change ∀ q, V.mem q Y ↔ V.mem q M.carrier ∧ ∃ w, offers V φ M.edges x q w at b
  have d (p) (h : O.valid p) : ∃ q, V.mem q Y ∧ Refines O q p := by
    obtain ⟨w,q,l,e⟩ := a x p ((M.valid _).mpr h)
    have r := (M.edge _ _).mp l
    exact ⟨q,(b _).mpr ⟨(M.valid _).mpr r.1,w,e⟩,r⟩
  obtain ⟨q,i,h⟩ := g.meets d
  obtain ⟨w,k⟩ := ((b _).mp h).2
  exact ⟨_,(silver_reversed M g f x w).mpr ⟨q,i,k⟩⟩

theorem supplies_iff [Countable V.obj] (M : Presentation O)
    (f : SilverLanguage.Formula (Fin 2)) :
    supplies V (silverReversed f) M.carrier M.edges ↔
      ∀ {G : Set V.obj}, ∀ g : Generic O G, silverHolds (extension M g) (silverEvery f) := by
  refine ⟨fun h {_} g => supplies_at M g f h,?_⟩
  intro k x p b
  obtain ⟨G,g,i⟩ := generate O ((M.valid _).mp b)
  obtain ⟨a,u⟩ := (silver_every _ _).mp (k g) (g.name x)
  obtain ⟨w,rfl⟩ := as_name g a
  obtain ⟨q,j,l⟩ := (silver_reversed M g f x w).mp u
  obtain ⟨z,_,s,t⟩ := g.directed _ i _ j
  exact ⟨w,z,(M.edge _ _).mpr s,offer_mono (M := M) l t⟩

end IU13B2.Dyadic.InternalTree.Loom
