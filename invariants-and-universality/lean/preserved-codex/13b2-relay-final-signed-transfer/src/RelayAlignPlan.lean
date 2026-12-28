import RelayAlignNext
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

theorem Reindex.aligned_step [Countable V.obj] (w : Reindex V P L k χ H A U f D forms)
    (it : Iteration V P L T D₀) (o : V.Ordinal J) (sub : V.sub J V.omegaTwo)
    (cl : Clock V A Ω ρ J) (z : reachesCuts V P L A U f ρ J)
    (s : station V P L A J ρ i b N F) (u : V.mem d A) :
    ∃ j q K B, station V P L A J ρ j q K B ∧ through V P L ρ i b N F j q K B ∧
      onTime V P L J d j q B ∧ cutRecords V P L A U f ρ V.omega V.empty i j q K := by
  have i₀ := s.1
  have i₁ := s.2.1
  have m := cl.map
  obtain ⟨Q,X,c,e,r⟩ := s.get m
  have a : ∃ j, V.mem j J ∧ V.mem j A ∧ V.sub i j ∧ (V.mem d J → V.sub d j) := by
    by_cases t : V.mem d J
    · rcases o.2.2 _ _ i₀ t with rfl|l|l
      · exact ⟨_,i₀,i₁,refl _,fun _ => refl _⟩
      · exact ⟨_,t,u,o.2.1 _ t _ l,fun _ => refl _⟩
      exact ⟨_,i₀,i₁,refl _,fun _ => o.2.1 _ i₀ _ l⟩
    exact ⟨_,i₀,i₁,refl _,fun h => (t h).elim⟩
  obtain ⟨j,j₀,j₁,l,h⟩ := a
  have g : ∃ C, DenseOn V P L C ∧ V.mem C A ∧ (DenseOn V P L d → d = C) := by
    by_cases k : DenseOn V P L d
    · exact ⟨d,k,u,fun _ => rfl⟩
    exact ⟨P,⟨refl _,fun _ y => ⟨_,y,it.orderOn.refl _ y⟩⟩,w.basic.2.1,fun v => (k v).elim⟩
  obtain ⟨C,t,x,v⟩ := g
  have y := cl.inside _ i₁ i₀
  obtain ⟨B,r',u'⟩ := improve_agenda it w.basic (sub _ i₀) i₁ c x t y e r
  obtain ⟨R,r₁⟩ := cut_exists V P j
  obtain ⟨Y,s₁⟩ := cut_exists V P (V.app ρ j)
  obtain ⟨q,K,p',⟨p₀,n'⟩,rec'⟩ := z _ _ i₀ i₁ j₀ j₁ l _ _ _ _ _ _ (m.2 _ i₁).2
    (m.2 _ j₁).2 c e r₁ s₁ _ _ _ r'
  have k : necessary V P L q (improves V C L F B) := by
    intro a G g h
    have q₀ := ((s₁ _).mp p₀.1).1
    exact u' a _ g (g.weaker _ h _ ⟨q₀,((e _).mp r.1).1,(it.projections.restrict _ y _ _ q₀ p').2.1⟩)
  refine ⟨j,q,K,B,⟨j₀,j₁,_,_,_,(m.2 _ j₁).2,r₁,s₁,p₀⟩,
    ⟨l,_,_,(m.2 _ i₁).2,c,p',n',?_⟩,⟨h,?_⟩,rec'⟩
  · intro a G g h p hp
    have y := k a G g h _ hp
    exact ⟨t.1 _ y.1,y.2⟩
  intro a o' G g h p hp
  rw [v a]
  obtain ⟨_,z₀,_,_,un⟩ := (p₀.2.2.2 o' G g h).2.1
  refine ⟨(k _ _ g h _ hp).1,?_⟩
  intro q hq
  rw [un _ hp,un _ hq]
  exact it.orderOn.refl _ z₀

def aligneding (V : ZFCModel.{0}) (P L A U f ρ Ω z J w x y : V.obj) :=
  ∃ n m i b N F j q K B d, tuple5 V x n i b N F ∧ tuple5 V y m j q K B ∧
    m = V.succ n ∧ V.atPair w n d ∧ through V P L ρ i b N F j q K B ∧ onTime V P L J d j q B ∧
    cutRecords V P L A U f ρ Ω z i j q K

theorem dAligning (V : ZFCModel.{0}) [Countable V.obj] (P L A U f ρ Ω z J w x y : Nat) :
    V.D (fun s => aligneding V (s P) (s L) (s A) (s U) (s f) (s ρ) (s Ω) (s z) (s J) (s w) (s x) (s y)) := by
  unfold aligneding
  repeat first | apply dCutRecords | apply dThrough | apply dOnTime | apply dTuple5 | apply D.atPair | apply D.succEq | apply D.both | apply D.some

def alignedPlan (V : ZFCModel.{0}) (P L A U f ρ g : V.obj) :=
  ∀ n i b N F, V.mem n V.omega → cell V g n i b N F →
    ∃ j q K B, cell V g (V.succ n) j q K B ∧ cutRecords V P L A U f ρ V.omega V.empty i j q K

theorem aligned_exists [Countable V.obj] (w : Reindex V P L k χ H A U f D forms)
    (it : Iteration V P L T D₀) (o : V.Ordinal J) (sub : V.sub J V.omegaTwo)
    (cl : Clock V A Ω ρ J) (z : reachesCuts V P L A U f ρ J)
    (m : V.Map π V.omega A) (s : station V P L A J ρ i b N F) :
    ∃ g, RouteIn V P L A J ρ π g ∧ cell V g V.empty i b N F ∧
      alignedPlan V P L A U f ρ g := by
  obtain ⟨S,h⟩ := run_book V P L A J ρ
  obtain ⟨_,u⟩ := V.relate S S (push P (push L (push A (push U (push f (push ρ (push V.omega (push V.empty (push J (V.env π))))))))))
    (fun e => aligneding V (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 10) (e 11) (e 0) (e 1)) (by apply dAligning)
  change V.Rel S S _ (aligneding V P L A U f ρ V.omega V.empty J π) at u
  obtain ⟨l,c,r⟩ := select u (by
    intro x y
    obtain ⟨n,_,_,_,_,k,v,t⟩ := (h _).mp y
    obtain ⟨j,q,K,B,k₀,k₁,k₂⟩ := w.aligned_step it o sub cl z t (m.2 _ v).1
    let y₀ := V.ordered (V.succ n) (V.ordered j (V.ordered q (V.ordered K B)))
    have a : tuple5 V y₀ (V.succ n) j q K B := ⟨_,⟨_,_,rfl,rfl,rfl⟩,rfl⟩
    exact ⟨_,(h _).mpr ⟨_,_,_,_,_,a,V.laws.infinity.1.2 _ v,k₀⟩,
      _,_,_,_,_,_,_,_,_,_,_,k,a,rfl,(m.2 _ v).2,k₁,k₂⟩)
  let x := V.ordered V.empty (V.ordered i (V.ordered b (V.ordered N F)))
  have y : tuple5 V x V.empty i b N F := ⟨_,⟨_,_,rfl,rfl,rfl⟩,rfl⟩
  have start := (h x).mpr ⟨_,_,_,_,_,y,V.laws.infinity.1.1,s⟩
  obtain ⟨g,v,d⟩ := V.iterate c start
  have move : ∀ n i b N F, V.mem n V.omega → cell V g n i b N F →
      ∃ j q K B, cell V g (V.succ n) j q K B ∧ through V P L ρ i b N F j q K B ∧
        onTime V P L J (V.app π n) j q B ∧ cutRecords V P L A U f ρ V.omega V.empty i j q K := by
    rintro n i b N F n₀ ⟨x,k,y⟩
    have a : aligneding V P L A U f ρ V.omega V.empty J π x (V.app g (V.succ n)) := by
      rw [V.run_eval c v d _ n₀,←map_at v k]
      exact r _ (v.2 _ n₀).1
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,e,t,rfl,i',b',l'⟩ := a
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_unique y e
    rw [map_at m i']
    exact ⟨_,_,_,_,⟨_,(v.2 _ (V.laws.infinity.1.2 _ n₀)).2,t⟩,b',l'⟩
  refine ⟨g,⟨m,⟨_,v⟩,?_,?_,?_⟩,⟨_,d.1,y⟩,?_⟩
  · refine V.induct (V.env g) (fun e => ∃ i b N F, cell V (e 1) (e 0) i b N F)
      (by unfold cell tuple5 Rise.Record; int16410) ⟨_,_,_,_,_,d.1,y⟩ ?_
    rintro n n₀ ⟨_,_,_,_,a⟩
    obtain ⟨_,_,_,_,t,_⟩ := move _ _ _ _ _ n₀ a
    exact ⟨_,_,_,_,t⟩
  · rintro n i b N F n₀ ⟨x,k,y⟩
    obtain ⟨_,_,_,_,_,t,_,a⟩ := (h _).mp (v.2 _ n₀).1
    rw [map_at v k] at t
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := tuple_unique y t
    exact a
  · intro n i b N F w s
    obtain ⟨_,_,_,_,a,b,c,_⟩ := move _ _ _ _ _ w s
    exact ⟨_,_,_,_,a,b,c⟩
  intro n i b N F w s
  obtain ⟨_,_,_,_,a,_,_,c⟩ := move _ _ _ _ _ w s
  exact ⟨_,_,_,_,a,c⟩

end IU13B2.Dyadic.InternalTree.Loom
