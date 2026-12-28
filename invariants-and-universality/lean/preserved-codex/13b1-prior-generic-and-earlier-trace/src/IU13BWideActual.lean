import IU13BWideMounted

namespace IU13B1.Wide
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
open IU13B1.Supports IU13B1.Motion IU13B2.Dyadic.InternalTree.Reading
variable (s₀ : Cross.Stage V P L T D Q R a) (g : Generic (internalOrder s₀.it.orderOn) G)
    (A₀ : Stock (s₀.world g)) (z₀ : Generic (tripleOrder A₀) (s₀.active g A₀))
variable {Y₀ S₀ T₀ B₀ t₀ F₀ w₀ c₀ b₀ ρ σ C' E'₀ J₀ p' q' V₀ n₀ : (s₀.world g).obj}
  (k : Cut V P d J) (d₀ : V.mem d V.omegaTwo) (i : V.mem a d)
  (v : Carrier (checkInclusion s₀.site (s₀.before g)) J a (segment V G Q) Y₀)
variable {r₀ D₀ f₀ U₀ y₀ E₀ x₀ z₁ a₁ f₁ : (s₀.world g).obj}
  {Z₀ Z₁ : Set (s₀.world g).obj} {yes : Bool} {θ : Formula}
variable {H₀ h₀ l₀ l₁ b₁ U₁ τ₁ K₁ t₁ : (s₀.world g).obj}


theorem actual [Countable V.obj] (sys : System V P L T D φ ψ)
    (c : Comparison s₀ g A₀ z₀ S₀) :
    let M := s₀.world g
    let e := checkInclusion s₀.site (s₀.before g)
    ∃ d, ∃ i : V.mem a d, ∃ d₀ : V.mem d V.omegaTwo, V.Cofinality V.omegaOne d ∧
    ∃ J, ∃ k : Cut V P d J, ∃ Y₀, ∃ v : Carrier e J a (segment V G Q) Y₀,
    let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v)
    ∃ f, GraphName B (e.j a) (filterObj s₀.site (s₀.before g)) (e.j R) f ∧
      ∀ h, Pairing M h → ∃ U p τ q t K b H l u r X Y w n w₀ w₁,
        Evaluator B h M.empty (M.succ M.one) M.empty U ∧
        p ∈ projected e (segment V G J) ∧ Reliable B h p τ ∧ Short.Trace B S₀ f U τ p ∧
        q ∈ projected e (segment V G J) ∧ Digital B t K b τ p q ∧
        M.AtMost H M.omega ∧ M.sub H (C M) ∧ Short.Free B f q H ∧
        Display B l h u r X Y w n t K b ∧ real M w₀ ∧ real M w₁ ∧
        ∀ θ : Formula, ∃ ζ, Reader B h l t K f U b τ w₀ w₁ θ ζ ∧
          ((∀ x y, real M x → real M y →
              θ.holds M.mem (data M B.carrier B.edges t K f U b x y w₀)) →
            ∃ yes x y, Focus B h t K f U b H q yes ζ w₁ x y ∧
              ¬AtFull s₀ g k d₀ i yes t K f U b x y ∧
              ∀ T' C' E' u' K' f' U' a' t', Decoded M yes ζ w₁ x y T' C' E' u' K' f' U' a' t' →
                Decoded M yes θ w₀ x y T' C' E' u' K' f' U' a' t' ∧
                Applies s₀ g k d₀ i v h l t K f U b τ T' C' E' u' a' t' U' x y yes) := by
  intro M e
  have := extension_countable s₀.site (s₀.before g)
  obtain ⟨d,i,d₀,cf,J,k,Y₀,v,_,_,f,gr,_,out⟩ := c
  let B := Cross.graph (tail_order _ (cut_order s₀.it.orderOn k) v)
  refine ⟨d,i,d₀,cf,J,k,Y₀,v,f,gr,?_⟩
  intro h pair
  obtain ⟨U,ev,p,τ,q,t,K,b,H,hp,rel,tr,hq,dig,hn,hs,free,ask,_⟩ := out h pair
  obtain ⟨l,u,r,X,Y,w,n,w₀,w₁,dis,h₀,h₁,m⟩ := reader B pair dig ev f
  refine ⟨U,p,τ,q,t,K,b,H,l,u,r,X,Y,w,n,w₀,w₁,ev,hp,rel,tr,hq,dig,hn,hs,free,dis,h₀,h₁,?_⟩
  intro θ
  obtain ⟨ζ,j⟩ := m θ
  refine ⟨ζ,j,?_⟩
  intro valid
  obtain ⟨yes,x,y,a',e'⟩ := ask ζ w₁ h₁ (fun x y l z => j.1 x y l z (valid x y l z))
  refine ⟨yes,x,y,a',e',?_⟩
  intro T' C' E' u' K' f' U' b' t' d'
  obtain ⟨d'',z⟩ := j.2 _ _ _ _ _ _ _ _ _ _ _ _ a'.1 d'
  exact ⟨d'',applies s₀ g k d₀ i v sys z⟩

end IU13B1.Wide
