import IU13BPriorTriple

namespace IU13B1.Prior
open IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000
open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}
open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short
open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}
open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}
variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}


variable (e : Inclusion V W') (w : Collapse V H A U f l₀)

include w in
theorem graph_below (a : V.mem x A) (z w' : V.obj) :
    V.atPair (V.app f x) z w' ↔
      ∃ y p, V.mem y A ∧ V.mem p A ∧ V.atPair x y p ∧ V.app f y = z ∧ V.app f p = w' := by
  constructor
  · intro h
    obtain ⟨y,m,rfl⟩ := w.maps.2 _ (w.transitive _ (w.maps.1.2 _ a).1 _
      (show V.mem (V.ordered z w') (V.app f x) from h) |> fun q => (Certificate.ordered_inside w.transitive q).1)
    obtain ⟨p,n,rfl⟩ := w.maps.2 _ (Certificate.ordered_inside w.transitive
      (w.transitive _ (w.maps.1.2 _ a).1 _ h)).2
    exact ⟨_,_,m,n,(w.graph_entry a m n).mp h,rfl,rfl⟩
  rintro ⟨_,_,m,n,r,rfl,rfl⟩
  exact (w.graph_entry a m n).mpr r

include w in
theorem lifted_frame {F' I' : W'.obj}
    (t' : V.isTrans T)
    (thin : Thin W' (e.j A) (e.j f) F' I') (c : Children W' (e.j T) (e.j A) F') :
    Frame W' (e.j T) (e.j A) (e.j f) F' I' := by
  refine ⟨⟨_,StemCode.lift_map e w.maps.1⟩,trans_image e t',thin,c,?_,
    StemCode.lift_inj e w.maps.1 w.injective⟩
  intro x a z v
  obtain ⟨x',k,rfl⟩ := (e.members _ _).mp a
  rw [StemCode.lift_app e w.maps.1 k]
  constructor
  · intro h
    obtain ⟨y',v',h',rfl,rfl⟩ := Large.Emb.Eval.old_edge e h
    obtain ⟨y,p,m,n,r,rfl,rfl⟩ := (graph_below w k _ _).mp h'
    exact ⟨_,_,(e.mem _ _).mpr m,(e.mem _ _).mpr n,(e.graph _ _ _).mpr r,
      (StemCode.lift_app e w.maps.1 m),(StemCode.lift_app e w.maps.1 n)⟩
  rintro ⟨y,p,m,n,r,rfl,rfl⟩
  obtain ⟨u,i,rfl⟩ := (e.members _ _).mp m
  obtain ⟨v,j,rfl⟩ := (e.members _ _).mp n
  rw [StemCode.lift_app e w.maps.1 i,StemCode.lift_app e w.maps.1 j]
  exact (e.graph _ _ _).mpr ((w.graph_entry k i j).mpr ((e.graph _ _ _).mp r))

end IU13B1.Prior
