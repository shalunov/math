import IU13BGapPanel

namespace IU13B1.Gap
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
variable {i c m w : V.obj}

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

open IU13B1.Prior


theorem union_below (o : V.Ordinal d) (h : V.sub W d) :
    V.sub (V.sUnion W) d ∧ V.Ordinal (V.sUnion W) := by
  have m : V.sub (V.sUnion W) d := by
    intro x l
    obtain ⟨y,u,r⟩ := (V.laws.union_spec _ _).mp l
    exact o.1 _ (h _ u) _ r
  refine ⟨m,?_,fun x i => o.2.1 _ (m x i),fun x y i j => o.2.2 _ _ (m x i) (m y j)⟩
  intro x a z b
  obtain ⟨y,u,r⟩ := (V.laws.union_spec _ _).mp a
  exact (V.laws.union_spec _ _).mpr ⟨y,u,o.2.1 _ (h _ u) _ r _ b⟩

theorem strict_sup (e : Inclusion V V') (pres : e.j V.omegaOne = V'.omegaOne)
    (dd : V.mem d V.omegaTwo) (cf : V.Cofinality V.omegaOne d)
    {W : V'.obj} (s : V'.sub W (e.j d)) (u : Count V' W) :
    V'.mem (V'.sUnion W) (e.j d) := by
  have o := ord_mem V.laws.omegaTwo_spec.1.1 dd
  obtain ⟨b,m,l⟩ := cofinal_bound e pres cf o s u
  obtain ⟨k,t⟩ := union_below (ordinal_up e (ord_mem o m)) l
  rcases ord_compare t (ordinal_up e o) with y|y
  · exact (not_self (k _ (y _ ((e.mem _ _).mpr m)))).elim
  exact y

theorem sup_active (sp : Spine V A a d W t j) (top : V.mem d V.omegaTwo)
    (lim : NoLast V d) (next : ClosedNext V A) (pos : V.mem a d) :
    V.sub W (V.sUnion W) := by
  intro i w
  exact (V.laws.union_spec _ _).mpr ⟨_,active_next sp top lim next pos w,
    (V.mem_succ _ _).mpr (.inr rfl)⟩

theorem sup_gap (sp : Spine V A a d W t j) (top : V.mem d V.omegaTwo) (low : V.mem a A)
    (lim : NoLast V d) (next : ClosedNext V A) (pos : V.mem a d)
    (h : V.mem (V.sUnion W) d) :
    V.mem a (V.sUnion W) ∧ ¬V.mem (V.sUnion W) A ∧ NoLast V (V.sUnion W) := by
  have s := sup_active sp top lim next pos
  have u := s _ ((sp.coords a).mpr ⟨low,pos,not_self⟩)
  have o := ord_mem (ord_mem V.laws.omegaTwo_spec.1.1 top) h
  refine ⟨u,fun m => not_self (s _ ((sp.coords _).mpr ⟨m,h,fun z => not_self (o.1 _ u _ z)⟩)),?_⟩
  intro x l
  obtain ⟨y,w,r⟩ := (V.laws.union_spec _ _).mp l
  rcases successor_above o l (s _ w) r with v|v
  · exact v.symm ▸ s _ w
  exact o.1 _ (s _ w) _ v

end IU13B1.Gap
