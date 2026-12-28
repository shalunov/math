import WeftMeeting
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

theorem win_below (a : wins V φ X R M.edges x p w) (l : Refines O q p) :
    wins V φ X R M.edges x q w := by
  refine ⟨a.1,offer_mono (M := M) a.2.1 l,?_⟩
  rintro y h k ⟨z,i,u⟩
  exact a.2.2 _ h k ⟨z,(M.edge _ _).mpr (((M.edge _ _).mp i).trans l),u⟩

theorem weighted_value (g : Generic O G) (r : V.WellOrder X R)
    (hp : p ∈ G) (a : wins V φ X R M.edges x p w)
    (k : ∀ b q, V.atPair N b q ↔ weighted V φ X R M.edges x b q) :
    g.name N = g.name w := by
  apply extensional M g
  intro i
  constructor
  · intro e
    obtain ⟨b,q,h,u,rfl⟩ := (g.members _ _).mp e
    obtain ⟨w',t,d,j,s⟩ := (k _ _).mp u
    have eq := win_unique (M := M) r g hp h a d
    subst w'
    exact (g.members _ _).mpr ⟨_,_,g.weaker _ h _ ((M.edge _ _).mp s),j,rfl⟩
  intro e
  obtain ⟨b,q,h,u,rfl⟩ := (g.members _ _).mp e
  obtain ⟨z,t,j,l⟩ := g.directed _ hp _ h
  exact (g.members _ _).mpr ⟨_,_,t,(k _ _).mpr
    ⟨w,q,win_below (M := M) a j,u,(M.edge _ _).mpr l⟩,rfl⟩

/-- One ground name, fixed before the generic, for a binary relation
that need not have unique witnesses. This also handles new parameters. -/
theorem uniform_choice (M : Presentation O) (f : SilverLanguage.Formula (Fin 2)) (x : V.obj) :
    ∃ N, (∀ i, V.mem i N → ∃ b p, i = V.ordered b p) ∧
      ∀ {G : Set V.obj}, ∀ g : Generic O G,
      (∃ a, silverAt (extension M g) f (g.name x) a) ↔
        silverAt (extension M g) f (g.name x) (g.name N) := by
  obtain ⟨_,X,c,_⟩ := SyntaxAll.mix M (silverReversed f) x x
  obtain ⟨R,r,_⟩ := V.wellorder X
  obtain ⟨N,k,t⟩ := weighted_name M (silverReversed f) X R x
  refine ⟨N,t,fun {G} g => ⟨?_,fun h => ⟨_,h⟩⟩⟩
  rintro ⟨a,u⟩
  obtain ⟨w,rfl⟩ := as_name g a
  obtain ⟨p,h,l⟩ := (silver_reversed M g f x w).mp u
  obtain ⟨q,i,y,b⟩ := winning_seen (M := M) c r g h l
  rw [weighted_value (M := M) g r i b k]
  exact (silver_reversed M g f x y).mpr ⟨q,i,b.2.1⟩

end IU13B2.Dyadic.InternalTree.Loom
