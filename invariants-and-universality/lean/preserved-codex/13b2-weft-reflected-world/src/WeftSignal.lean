import WeftPrefixOrder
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
variable {φ ψ θ ζ : Formula} {D₀ D₁ Γ π₀ Z J T₁ X₁ Y₁ : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets} {forms : List Formula}

def PriorSignals (V : ZFCModel.{0}) (ζ : Formula) (Γ Q L : V.obj) :=
  ∀ p a x i y, V.mem p Q → V.atPair p a x → Yes V ζ Γ a x i y →
    V.mem y Q ∧ early V y a ∧
      ∀ z, V.mem z Q → early V z a → V.atPair L z y → Yes V ζ Γ a x i z

theorem prior_signals (sys : System V P L T D₀ φ ψ)
    (h : Workbook V φ θ P L π k Γ) (e : Encodes θ Printed)
    (c : Cut V P J Q) (o : V.Ordinal J) (ζ : Formula) : PriorSignals V ζ Γ Q L := by
  intro p a x i y p₀ v y₀
  obtain ⟨l,w⟩ := (c _).mp p₀
  obtain ⟨_,_,u,t⟩ := sys.iter.supports _ l
  obtain ⟨B,b⟩ := cut_exists V P a
  obtain ⟨R,r⟩ := cut_exists V P (V.succ a)
  obtain ⟨s,_⟩ := mount sys (u _ ((t _).mp ⟨_,v⟩)) b r
  obtain ⟨_,_,_,_,m⟩ := unpack h sys e s
  obtain ⟨z,d⟩ := (m _ _ _ _).mp y₀
  have f := smaller_cut c o (w _ ⟨_,v⟩) b
  obtain ⟨j,q⟩ := (f _).mp z
  refine ⟨j,q,?_⟩
  intro z z₀ z₁ z₂
  have k := (f _).mpr ⟨z₀,z₁⟩
  exact (m _ _ _ _).mpr ⟨k,signal_down s.site ((s.site.edge _ _).mpr ⟨k,
    ((m _ _ _ _).mp y₀).1,z₂⟩) d⟩

theorem local_bits (it : Iteration V Q L T D₀) (h : PriorSignals V ζ Γ Q L)
    (dom : ClosedDomains V Q A) (l : Lifts V Q L A) (d : BitGuard V ζ Q L Γ A)
    (g : Generic (internalOrder it.orderOn) G)
    (z : LocalFilter V Q L A I) (p₀ : V.mem p Q) (p₁ : V.mem p A) (v : V.atPair p a x)
    (u₀ : ∀ y, V.mem y Q → V.mem y A → early V y a → (y ∈ G ↔ y ∈ I)) (i₀ : V.mem i V.omega) :
    (∃ y ∈ G, Yes V ζ Γ a x i y) ↔ ∃ y ∈ I, Yes V ζ Γ a x i y := by
  obtain ⟨_,_,bound,u⟩ := it.supports _ p₀
  have a₀ := bound _ ((u _).mp ⟨_,v⟩)
  obtain ⟨B,c⟩ := cut_exists V Q a
  have hg := Bank13B2.project it.projections a₀ c ((meeting_iff _).mp g)
  constructor
  · rintro ⟨b,f,i'⟩
    obtain ⟨D,n,j⟩ := d a p x i (dom _ _ p₀ p₁ ⟨_,v⟩) p₁ p₀ v i₀
    obtain ⟨X,b',o,w⟩ := demand_at it (.inl a₀) c l n (guards_dense it c j)
    obtain ⟨y,y₀,y₁,y₂⟩ := z.meets X b' o
    obtain ⟨q,q₀,q₁,q₂⟩ := w _ y₂ y₁
    obtain ⟨q₃,q₄,q₅⟩ := (j _).mp q₀
    have j₀ := z.weak _ y₀ _ q₁ q₃ q₂
    have q₆ := (u₀ q q₃ q₁ q₄).mpr j₀
    refine ⟨q,j₀,q₅.resolve_right ?_⟩
    intro l₀
    obtain ⟨b₁,b₂,m⟩ := h _ _ _ _ _ p₀ v i'
    obtain ⟨a',a'₀,v₁,v₂⟩ := hg.directed q b ⟨q₆,(c _).mpr ⟨q₃,q₄⟩⟩ ⟨f,(c _).mpr ⟨b₁,b₂⟩⟩
    obtain ⟨j₁,j₂⟩ := (c _).mp a'₀.2
    exact l₀ _ j₁ j₂ v₁ (m _ j₁ j₂ v₂)
  rintro ⟨y,t,k⟩
  obtain ⟨y₀,y₁,_⟩ := h _ _ _ _ _ p₀ v k
  exact ⟨_,(u₀ _ y₀ (z.inside _ t).1 y₁).mpr t,k⟩

end IU13B2.Dyadic.InternalTree.Loom
