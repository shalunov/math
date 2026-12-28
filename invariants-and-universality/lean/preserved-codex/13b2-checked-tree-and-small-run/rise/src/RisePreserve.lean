import RiseAcross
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

open SyntaxAll Fragment
variable {φ₀ ψ₀ θ₀ : Formula} {Ω o : V.obj}

open Cross IU11121.Forcing.Syntax
open Construction
variable {D' : V.obj}
variable {D D₁ J₁ β₀ β₁ B₁ p₁ p₂ q₁ q₂ b₁ b₂ x₁ x₂ y₁ y₂ : V.obj}
variable {h : V.obj}


theorem preserve (sys : System V P L T D₀ φ₀ ψ₀) (o : V.Ordinal J) (s : V.sub J V.omegaTwo)
    (c : ClosedNext V A) (d : NoLast V J) (v : V.Onto w V.omega A) (dom : ClosedDomains V P A)
    (t : Trail V P L A J w f g h B) (s' : Guards V P L f g h)
    (j : Cut V P J R) (u : Threaded V f g q)
    (m₀ : V.mem m V.omega) :
    Tracks V R L J q (V.app h m) := by
  intro p d' e r r₀ rq rp
  have it := sys.iter
  have a₀ := (t.times.2 _ m₀).1
  obtain ⟨_,_,Q,l,_,f₀⟩ := t.tile _ m₀
  obtain ⟨p₀,_,d₀,d₁,b,db,pb⟩ := f₀.1 _ _ e
  obtain ⟨d'',pr⟩ := prefix_exists V d' J
  have hr := ((j _).mp r₀).1
  refine ⟨d'',pr,(it.order _ _ hr (prefix_condition it d₀ o pr)).mpr ?_⟩
  intro x y xy
  obtain ⟨dv,xj⟩ := (restrict_pair pr _ _).mp xy
  by_cases h₀ : V.mem x (V.app f m)
  · have g₀ := prefix_condition it d₀ (ord_mem V.laws.omegaTwo_spec.1.1 a₀) db
    have rb := it.transitive _ _ _ hr ((l _).mp p₀).1 g₀ rp pb
    exact (it.order _ _ hr g₀).mp rb _ _ ((restrict_pair db _ _).mpr ⟨dv,h₀⟩)
  obtain ⟨k,k₀,mk,kx,xk⟩ := crossing it s c d v t m₀ xj (dom _ _ d₀ d₁ ⟨_,dv⟩) h₀
  have a := s x xj
  have tr := route it t
  have km := itinerary_link it t m₀ k₀ mk
  have x₀ := down km.1 kx
  obtain ⟨_,_,K,j',b',f'⟩ := t.tile _ k₀
  have k₁ := V.laws.infinity.1.2 _ k₀
  obtain ⟨R',c',g'⟩ := s' _ k₀
  obtain ⟨_,_,_,c'',m',_⟩ := t.tile _ k₁
  obtain rfl := cut_unique c'' c'
  obtain ⟨b₁,l₁⟩ := prefix_exists V r x
  apply force_edge sys a hr l₁
  intro z z₀ z₁ zb
  have below' (a') (b₂ : V.mem a' P) (e' : early V a' x) (e₀ : V.atPair L r a') :=
    it.transitive _ _ _ z₀ (prefix_condition it hr (ord_mem V.laws.omegaTwo_spec.1.1 a) l₁)
      b₂ zb (compress it a hr l₁ b₂ e' e₀)
  have all := (thread_least it tr u hr).mp rq
  have zp := below' _ ((l _).mp p₀).1 (fun _ a => x₀ _ (((l _).mp p₀).2 _ a)) rp
  have zg := below' _ (t.rows.2 _ k₀).1
    (fun _ a => kx _ (((j' _).mp b'.1).2 _ a)) (all _ k₀)
  obtain ⟨y',p',u',y₀,y₁,yz,e',yp,ud⟩ := follow it a₀ (t.times.2 _ k₀).1 a b'.1
    kx l j' f₀ f' km.2.2 e z₀ z₁ zp zg
  obtain ⟨p₁,_,u₀,_⟩ := f'.1 _ _ e'
  have yb := it.transitive _ _ _ y₀ z₀
    (prefix_condition it hr (ord_mem V.laws.omegaTwo_spec.1.1 a) l₁) yz zb
  obtain ⟨w',v',i'⟩ := across it a (t.times.2 _ k₁).1 xk c' hr l₁ y₀ y₁ yb
    ((j' _).mp p₁).1 (fun _ n => kx _ (((j' _).mp p₁).2 _ n)) yp m'.1 (all _ k₁)
    e' u₀ ud d₀ dv g'
  exact ⟨_,_,y₀,y₁,yz,v',i'⟩

end IU13B2.Dyadic.InternalTree.Rise
