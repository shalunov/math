import RelayAlignRules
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

theorem Reindex.aligned_next [Countable V.obj] (w : Reindex V P L k χ H A U f D forms)
    (sys : System V P L T D₀ φ ψ) (cl : Clock V A Z ρ δ) (sub : V.sub δ V.omegaTwo)
    (a₀ : V.mem a A) (i : V.mem a δ) :
    aligned V P L A U f ρ a (V.succ a) := by
  intro u v Q X R Y l m c e n j b N F r
  obtain rfl := map_at cl.map l
  obtain rfl := map_at cl.map m
  rw [cl.moves _ a₀ i] at j
  obtain ⟨s,_,_,_,_,w₁⟩ := mount sys (sub _ i) c n
  obtain ⟨d,_,_,_,_,w₂⟩ := mount sys (cl.inside _ a₀ i) e j
  obtain ⟨M,r',scope,ag⟩ := trim_rows r
  obtain ⟨q,K,z,g,τ,t,u⟩ := w.tile_mix sys s w₁ a₀ w₂ r'
  refine ⟨q,K,z,⟨g.1,ag _ _ g.2⟩,?_⟩
  intro a' h _ k
  have eq := ((V.mem_succ _ _).mp h).resolve_left k
  subst a'
  obtain ⟨B,h⟩ := restricted_exists (cut_order d.it.orderOn e)
  obtain ⟨J,o⟩ := oneSignal_table V A U R L a f τ X Y (V.app ρ a) B
  have u' : successorRows w.pick.1.c d R a τ J := signal_correct w.pick.1.c w₂ h o
  exact ⟨_,_,_,Q,R,X,Y,M,τ,B,J,l,rfl,rfl,c,n,e,j,r'.2.1,scope,(rowData_iff w.pick.1.c.maps.1).mpr t,h,o,
    g.2,successor_agree (c := w.pick.1.c) r'.2.1 t u u' g.1.2.1 o.1 q⟩

theorem Clock.aligned_identity (cl : Clock V A Z ρ δ)
    (it : Iteration V P L T D₀) (a U f : V.obj) : aligned V P L A U f ρ a a := by
  intro u v Q X R Y l m c e n j b N F r
  have eq := (map_at cl.map l).symm.trans (map_at cl.map m)
  subst v
  have x := V.laws.ext Q R fun p => (c p).trans (n p).symm
  have y := V.laws.ext X Y fun p => (e p).trans (j p).symm
  subst Y R
  obtain ⟨l,t⟩ := (e _).mp r.1
  exact ⟨b,N,earlier_prefix it l t,⟨r,fun _ _ _ _ _ _ => Iff.rfl⟩,fun _ m _ k => (k m).elim⟩

theorem Clock.alignJoin (cl : Clock V A Z ρ δ)
    (it : Iteration V P L T D₀) (sub : V.sub δ V.omegaTwo)
    (i₀ : V.mem i A) (j₀ : V.mem j A) (j₁ : V.mem j δ)
    (i₁ : V.mem i δ) (h : V.sub i j) (x : aligned V P L A U f ρ i j) (y : aligned V P L A U f ρ j a) :
    aligned V P L A U f ρ i a := by
  intro u v Q X R Y l m c e n d b N F r
  obtain rfl := map_at cl.map l
  obtain ⟨B,z⟩ := cut_exists V P j
  obtain ⟨C,t⟩ := cut_exists V P (V.app ρ j)
  have g := (cl.map.2 _ j₀).2
  obtain ⟨q,K,q₀,⟨pq,hq⟩,jx⟩ := x _ _ _ _ _ _ l g c e z t _ _ _ r
  obtain ⟨p,M,p₀,⟨pr,hr⟩,jy⟩ := y _ _ _ _ _ _ g m z t n d _ _ _ pq
  have keep : ∀ (o : OrderOn V P L) (G : Set V.obj), Generic (internalOrder o) G → p ∈ G → q ∈ G := by
    intro o G g' p'
    have p₁ := ((d _).mp pr.1).1
    exact g'.weaker _ p' _ ⟨p₁,((t _).mp pq.1).1,
      (it.projections.restrict _ (cl.inside _ j₀ j₁) _ _ p₁ p₀).2.1⟩
  refine ⟨p,M,prefix_trans (cl.order _ _ i₀ j₀ h i₁ (.inl j₁)) p₀ q₀,⟨pr,?_⟩,?_⟩
  · intro o G g' p' r' u'
    exact (hr o _ g' p' _ (cut_inside c z h _ u')).trans (hq o _ g' (keep o _ g' p') _ u')
  intro a' v' m' k'
  by_cases l : V.mem a' j
  · have s : V.sub (V.succ a') j := by
      intro r u
      exact ((V.mem_succ _ _).mp u).elim
        ((ord_mem V.laws.omegaTwo_spec.1.1 (sub _ j₁)).1 _ l _) (fun f => f ▸ l)
    exact (jx _ l m' k').move keep s z hr
  exact jy _ v' m' l

end IU13B2.Dyadic.InternalTree.Loom
