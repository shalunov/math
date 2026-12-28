import RiseLaunch
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Rise
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}
variable {W : Stock V} {J B₀ Z : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}
open IU11121.Forcing IU11121.Extension FirstTrace StemCode
variable {O : IU11121.Forcing.Order V.toSets} {G : Set V.obj}

open Cross
variable (σ₀ : Cross.Stage V P L T D₀ Q R a)
variable (h₀ : Generic (internalOrder σ₀.it.orderOn) G)
variable (W₀ : Stock (σ₀.world h₀)) (t₀ : DyadicTables T D₀ a σ₀.site (σ₀.before h₀) W₀)

local notation "I" => segment V G Q

include σ₀
theorem launch_dense [Countable V.obj] (t : ∀ {G} (h : Generic (internalOrder σ₀.it.orderOn) G),
    ∃ W : Stock (σ₀.world h), DyadicTables T D₀ a σ₀.site (σ₀.before h) W)
    (o : Locus V Q R a X) : DenseOn V Q L X := by
  refine ⟨fun _ m => ((o _).mp m).1,?_⟩
  intro x i
  obtain ⟨G,h,j⟩ := generate (internalOrder σ₀.it.orderOn) ((σ₀.left _).mp i).1
  obtain ⟨W,t⟩ := t h
  obtain ⟨_,_,hp,_,z,_⟩ := (σ₀.active_generic h W t).nonempty
  obtain ⟨y,l,m,w⟩ := σ₀.insert_at h ⟨j,i⟩ (σ₀.slot h hp z)
  obtain ⟨p,d,e,f,g⟩ := append_value σ₀.it σ₀.here ((σ₀.left _).mp l.2).1 ((σ₀.left _).mp l.2).2 w
  exact ⟨_,(o _).mpr ⟨l.2,_,_,(σ₀.right _).mpr ⟨d,e⟩,g,f⟩,m⟩

theorem begin_fiber [Countable V.obj]
    (t : ∀ {G} (h : Generic (internalOrder σ₀.it.orderOn) G),
      ∃ W : Stock (σ₀.world h), DyadicTables T D₀ a σ₀.site (σ₀.before h) W)
    (hit : Reading.Hits V σ₀.site.carrier σ₀.site.edges A I)
    (l : Launch V Q R a A) (i : V.mem p R) (m : V.mem p A)
    (pr : Bank13B2.Prefix V p a x) (ex : x ∈ I) :
    ∃ r u, Fiber V a R I r u ∧ V.mem r A ∧
      ∀ q y, V.mem q R → V.atPair L q r → Bank13B2.Prefix V q a y → V.atPair L y x → V.atPair L q p := by
  by_cases z : ∃ u, V.atPair p a u
  · obtain ⟨u,k⟩ := z
    exact ⟨p,u,⟨i,k,_,ex,pr⟩,m,fun _ _ _ e _ _ => e⟩
  obtain ⟨D,j,o,w⟩ := l
  have d := launch_dense σ₀ t o
  have dn : DenseOn V σ₀.site.carrier σ₀.site.edges D := by
    refine ⟨fun _ i => (σ₀.site.valid _).mpr (d.1 _ i),?_⟩
    intro t ht
    obtain ⟨_,u,s⟩ := d.2 _ ((σ₀.site.valid _).mp ht)
    exact ⟨_,u,(σ₀.site.edge _ _).mpr ⟨d.1 _ u,(σ₀.site.valid _).mp ht,s⟩⟩
  obtain ⟨b,g,n,k⟩ := hit D j dn
  obtain ⟨r,u,a₁,b₁,c₁,d₁⟩ := w b n k
  refine ⟨_,_,⟨a₁,c₁,_,g,d₁⟩,b₁,?_⟩
  intro q y q₀ _ e f
  obtain ⟨p₀,p₁⟩ := (σ₀.right _).mp i
  exact append_below σ₀.it σ₀.here p₀ p₁ ((σ₀.right _).mp q₀).1 pr e f
    (fun u k => (z ⟨u,k⟩).elim)

end IU13B2.Dyadic.InternalTree.Rise
