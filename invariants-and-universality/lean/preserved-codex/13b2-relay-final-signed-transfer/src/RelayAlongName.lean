import RelayAlong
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

theorem along_represents {s : Cross.Stage V P L T D₀ Q R a}
    {g : Generic (internalOrder s.it.orderOn) G}
    {F : Set (s.world g).obj}
    (i : permitted V T a (segment V G Q) v) (k : (s.before g).name v ∈ F)
    (m : x ∈ segment V G Q) :
    ∃ p ∈ alongClosure s g F, V.atPair p a v ∧ V.atPair L p x := by
  obtain ⟨y,b,l,r⟩ := s.insert_at g m i
  obtain ⟨p,j,h,pr,t⟩ := append_value s.it s.here ((s.left _).mp b.2).1 ((s.left _).mp b.2).2 r
  have p₀ := (s.right _).mpr ⟨j,h⟩
  have f' : Fiber V a R (segment V G Q) p v := ⟨p₀,t,_,b,pr⟩
  exact ⟨_,⟨p₀,_,⟨_,f',k⟩,s.it.orderOn.refl _ j⟩,t,
    s.it.transitive _ _ _ j ((s.left _).mp b.2).1 ((s.left _).mp m.2).1
      (s.it.projections.restrict _ s.here _ _ j pr).2.1 l⟩

theorem along_segment {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) G}
    {W : Stock (s.world g)} {F : Set (s.world g).obj}
    (h : DyadicTables T D₀ a s.site (s.before g) W) (t : Generic (tripleOrder W) F) :
    segment V (alongClosure s g F) Q = segment V G Q := by
  ext x
  constructor
  · rintro ⟨⟨_,_,⟨_,⟨m,_,_,y,b⟩,_⟩,d⟩,a⟩
    have j := (s.left _).mp a
    exact (s.before_meets g).weak _ _ y a
      ((s.it.projections.restrict _ s.here _ _ ((s.right _).mp m).1 b).2.2.1 _ j.1 j.2 d)
  intro m
  obtain ⟨p,n⟩ := t.nonempty
  obtain ⟨_,b,rfl⟩ := h.full _ (t.valid p n)
  obtain ⟨_,l,_,d⟩ := along_represents b n m
  have u := cut_inside s.left s.right (fun _ r => (V.mem_succ _ _).mpr (.inl r)) _ m.2
  exact ⟨((meeting_iff _).mp (along_generic h t)).weak _ _ l u d,m.2⟩

theorem along_slots {s : Cross.Stage V P L T D₀ Q R a} {g : Generic (internalOrder s.it.orderOn) G}
    {W : Stock (s.world g)} {F : Set (s.world g).obj}
    (h : DyadicTables T D₀ a s.site (s.before g) W) (t : Generic (tripleOrder W) F)
    (v : (s.world g).obj) :
    v ∈ F ↔ ∃ p ∈ alongClosure s g F, ∃ i, V.atPair p a i ∧
      IU11121.Forcing.Refines (tripleOrder W) ((s.before g).name i) v := by
  constructor
  · intro m
    obtain ⟨i,b,rfl⟩ := h.full _ (t.valid _ m)
    have x := b.choose_spec.1
    obtain ⟨_,l,r,_⟩ := along_represents b m x
    exact ⟨_,l,_,r,self (t.valid _ m)⟩
  rintro ⟨p,⟨pm,q,⟨i,n,b⟩,l⟩,j,r,w⟩
  obtain ⟨x,d⟩ := prefix_exists V p a
  have x₀ := (s.it.projections.restrict _ s.here _ _ ((s.right _).mp pm).1 d)
  have xq := (s.left _).mpr ⟨x₀.1,prefix_early d⟩
  have xy : x ∈ segment V G Q := by
    rw [←along_segment h t]
    exact ⟨⟨cut_inside s.left s.right (fun _ y => (V.mem_succ _ _).mpr (.inl y)) _ xq,
      _,⟨_,n,b⟩,s.it.transitive _ _ _ ((s.right _).mp n.1).1 ((s.right _).mp pm).1 x₀.1 l x₀.2.1⟩,xq⟩
  have z : Fiber V a R (segment V G Q) p j := ⟨pm,r,_,xy,d⟩
  obtain ⟨a',k,c⟩ := fiber_below s z n.1 l n.2.2
  obtain rfl := Rise.functional s n.1 n.2.1 k.2.1
  exact t.weaker _ (t.weaker _ b _ ⟨h.names _ (permit s n),h.names _ (permit s z),
    (h.compares _ _ (permit s n) (permit s z)).mpr c⟩) _ w

end IU13B2.Dyadic.InternalTree.Loom
