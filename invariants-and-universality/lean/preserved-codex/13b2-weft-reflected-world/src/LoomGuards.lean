import LoomOriginal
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
variable {φ ψ : Formula} {D₀ : V.obj} {O : IU11121.Forcing.Order V.toSets}


variable {θ ζ : Formula} {Γ : V.obj}

theorem guarded_hit (sys : System V P L T D₀ φ ψ)
    (h : Workbook V φ θ P L π k Γ) (e : Encodes θ Printed)
    (r : Rise.Ready V P L A) (d : BitGuard V ζ P L Γ A)
    (g : Generic (internalOrder sys.iter.orderOn) G)
    (z : Hits V P L A G) (p₀ : V.mem p P) (p₁ : V.mem p A) (v : V.atPair p a x)
    (i₀ : V.mem i V.omega) :
    (∃ y ∈ G, Yes V ζ Γ a x i y) ↔
      ∃ y ∈ G, V.mem y A ∧ Yes V ζ Γ a x i y := by
  obtain ⟨_,_,dom,_,_,_,_,l,_⟩ := r
  obtain ⟨_,_,bound,u⟩ := sys.iter.supports _ p₀
  have a₀ := bound _ ((u _).mp ⟨_,v⟩)
  obtain ⟨Q,c⟩ := cut_exists V P a
  obtain ⟨R,t⟩ := cut_exists V P (V.succ a)
  obtain ⟨s,_⟩ := mount sys a₀ c t
  obtain ⟨_,_,_,_,m⟩ := unpack h sys e s
  obtain ⟨D,n,j⟩ := d a p x i (dom _ _ p₀ p₁ ⟨_,v⟩) p₁ p₀ v i₀
  obtain ⟨X,b,o,w⟩ := demand_at sys.iter (.inl a₀) c l n (guards_dense sys.iter c j)
  obtain ⟨y,y₀,y₁,y₂⟩ := z X b o
  obtain ⟨q,q₀,q₁,q₂⟩ := w _ y₂ y₁
  obtain ⟨q₃,q₄,q₅⟩ := (j _).mp q₀
  have q₆ := g.weaker _ y₀ q ⟨g.valid _ y₀,q₃,q₂⟩
  refine ⟨?_,fun ⟨_,k,_,a⟩ => ⟨_,k,a⟩⟩
  rintro ⟨b,f,i'⟩
  refine ⟨q,q₆,q₁,q₅.resolve_right ?_⟩
  intro l₀
  obtain ⟨b₁,b₂⟩ := (m _ _ _ _).mp i'
  obtain ⟨a',a'₀,v₁,v₂⟩ := (s.before g).directed q ⟨q₆,(c _).mpr ⟨q₃,q₄⟩⟩ b ⟨f,b₁⟩
  obtain ⟨j₁,j₂⟩ := (c _).mp a'₀.2
  exact l₀ _ j₁ j₂ v₁.2.2 ((m _ _ _ _).mpr
    ⟨a'₀.2,signal_down s.site ((s.site.edge _ _).mpr v₂) b₂⟩)

end IU13B2.Dyadic.InternalTree.Loom
