import RelayRow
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

theorem finite_word_inside (h : FirstTrace.Fragment V U) (i : V.mem k V.omega)
    (m : V.sub x k) : V.mem x U :=
  finite_inside h (fun _ l => h.transitive _ h.omega _ (small i _ (m _ l)))
    (finite_of_le (sub_bound m) i)

theorem valid_inside (h : FirstTrace.Fragment V U) (v : ValidStems W S) (m : V.mem s S) :
    V.mem s U := by
  obtain ⟨_,b,_,_⟩ := rounded_bank W
  obtain ⟨d,p⟩ := valid_sub v b m
  apply finite_inside h _ p
  intro z j
  obtain ⟨_,_,_,_,rfl,i,k,u,w⟩ := (b _).mp (d _ j)
  exact h.ordered (h.transitive _ h.omega _ i) (h.ordered (h.transitive _ h.omega _ k)
    (h.ordered (finite_word_inside h k u) (finite_word_inside h i w)))

theorem row_components (h : V.isTrans U) (m : V.mem s U) (t : Row V s i k a b) :
    V.mem a U ∧ V.mem b U :=
  Fragment.components h (Fragment.components h (Fragment.components h (h _ m _ t)).2).2

theorem same_term (h : FirstTrace.Fragment V U) (x : Portion V U (C V) X)
    (m : V.mem s U) (j : V.mem k V.omega) :
    Term V V.omega X s i k ↔ Term V V.omega (C V) s i k := by
  constructor
  · rintro ⟨f,g,l⟩
    refine ⟨fun _ n _ a _ b r => f _ n _ ((x _).mpr ⟨(row_components h.transitive m r).1,a⟩)
      _ ((x _).mpr ⟨(row_components h.transitive m r).2,b⟩) r,?_,?_⟩
    · intro u v d
      obtain ⟨_,q,r,z⟩ := g _ ((x _).mpr ⟨finite_word_inside h j d,v⟩) d
      exact ⟨_,((x _).mp q).2,r,fun _ y b =>
        z _ ((x _).mpr ⟨(row_components h.transitive m b).2,y⟩) b⟩
    intro a b
    obtain ⟨_,u,_,v,_,d,_,e,o⟩ := l _ b
    exact ⟨_,((x _).mp u).2,_,((x _).mp v).2,_,((x _).mp d).2,_,((x _).mp e).2,o⟩
  rintro ⟨f,g,l⟩
  refine ⟨fun _ n _ a _ b => f _ n _ ((x _).mp a).2 _ ((x _).mp b).2,?_,?_⟩
  · intro u v d
    obtain ⟨_,q,r,z⟩ := g _ ((x _).mp v).2 d
    exact ⟨_,(x _).mpr ⟨(row_components h.transitive m r).2,q⟩,r,fun _ y =>
      z _ ((x _).mp y).2⟩
  intro a b
  obtain ⟨_,u,_,v,_,d,_,e,r,t,o⟩ := l _ b
  obtain ⟨w,y⟩ := row_components h.transitive m r
  obtain ⟨z,j'⟩ := row_components h.transitive m t
  exact ⟨_,(x _).mpr ⟨w,u⟩,_,(x _).mpr ⟨y,v⟩,_,(x _).mpr ⟨z,d⟩,
    _,(x _).mpr ⟨j',e⟩,r,t,o⟩

theorem same_stem (h : FirstTrace.Fragment V U) (x : Portion V U (C V) X) (m : V.mem s U) :
    Stem V V.omega X s ↔ Stem V V.omega (C V) s := by
  constructor
  · rintro ⟨_,l,t,w⟩
    refine ⟨_,l,?_,fun _ i _ k _ a _ b r =>
      w _ i _ k _ ((x _).mpr ⟨(row_components h.transitive m r).1,a⟩)
        _ ((x _).mpr ⟨(row_components h.transitive m r).2,b⟩) r⟩
    intro i j
    obtain ⟨_,n,d⟩ := t _ j
    exact ⟨_,n,(same_term h x m n).mp d⟩
  rintro ⟨_,l,t,w⟩
  refine ⟨_,l,?_,fun _ i _ k _ a _ b => w _ i _ k _ ((x _).mp a).2 _ ((x _).mp b).2⟩
  intro i j
  obtain ⟨_,n,d⟩ := t _ j
  exact ⟨_,n,(same_term h x m n).mpr d⟩

end IU13B2.Dyadic.InternalTree.Loom
