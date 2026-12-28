import RisePreserve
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


theorem demand_at (it : Iteration V P L T D₀) (e : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (j : Cut V P J R) (c : Lifts V P L A) (u : V.mem D A) (d : DenseOn V R L D) :
    ∃ X, V.mem X A ∧ DenseOn V P L X ∧
      ∀ y, V.mem y X → V.mem y A → ∃ z, V.mem z D ∧ V.mem z A ∧ V.atPair L y z := by
  obtain ⟨X,i,w,r⟩ := c _ u (fun _ f => ((j _).mp (d.1 _ f)).1)
  refine ⟨_,i,?_,r⟩
  rcases e with a|rfl
  · exact full_demand it a j w d
  obtain rfl := cut_unique j (whole it)
  refine ⟨fun _ f => ((w _).mp f).1,?_⟩
  intro x m
  obtain ⟨y,k,b⟩ := d.2 x m
  exact ⟨_,(w _).mpr ⟨d.1 _ k,_,k,it.orderOn.refl _ (d.1 _ k)⟩,b⟩

theorem occupy (sys : System V P L T D₀ φ₀ ψ₀) (o : V.Ordinal J) (s : V.sub J V.omegaTwo)
    (e : V.mem J V.omegaTwo ∨ J = V.omegaTwo)
    (c : ClosedNext V A) (d : NoLast V J) (v : V.Onto w V.omega A) (dom : ClosedDomains V P A)
    (t : Trail V P L A J w f g h B) (s' : Guards V P L f g h)
    (j : Cut V P J R) (r : Lifts V P L A)
    (q₀ : V.mem q R) (u : Threaded V f g q)
    (agree : ∀ i, V.mem i V.omega → Bank13B2.Prefix V q (V.app f i) (V.app g i)) :
    Reading.Master V R L A q := by
  refine ⟨q₀,?_⟩
  intro D i z y y₀ yq
  have it := sys.iter
  obtain ⟨X,b',x,w'⟩ := demand_at it e j r i z
  obtain ⟨n,k,h₀⟩ := v _ b'
  have l := (t.step _ k).2.2.2.2
  rw [h₀] at l
  have a := V.laws.infinity.1.2 _ k
  obtain ⟨j₀,_,Q,m,_,f'⟩ := t.tile _ a
  have tr := preserve sys o s c d v dom t s' j u a
  obtain ⟨p,d',y',b,y₁,yy,_,r'⟩ := advance it (s _ j₀) m j o (o.1 _ j₀)
    f' q₀ (agree _ a) tr y₀ yq
  obtain ⟨_,_,p₀,p₁,_⟩ := f'.1 _ _ b
  obtain ⟨z',a₀,a₁,pz⟩ := w' _ (l x p d' b) p₁
  obtain ⟨z₀,ez⟩ := (j _).mp (z.1 _ a₀)
  obtain ⟨u',i',f₀⟩ := fits_weaken it o p₀ z₀ pz ((j _).mp y₁).1 r'
  have eq := V.laws.ext u' z' fun t => (i' t).trans (earlier_prefix it z₀ ez t).symm
  exact ⟨_,a₁,a₀,_,y₁,yy,eq ▸ f₀⟩

end IU13B2.Dyadic.InternalTree.Rise
