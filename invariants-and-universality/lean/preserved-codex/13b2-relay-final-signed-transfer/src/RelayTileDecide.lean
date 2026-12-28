import RelayTileName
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

theorem Reindex.tile_move [Countable V.obj] (w : Reindex V P L k χ H A U f D forms)
    (a₀ : V.mem a A) (s : Cut V P a Q)
    {d : Cross.Stage V P L T D₀ X Y γ'}
    (r : preparedAt V P L A a Q X b N F) (n : namesRows V A f X N τ)
    (m : V.mem u X) (i : V.atPair L u b) (j : V.atPair L u t)
    (ft : V.atPair F p t) (pr : Bank13B2.Prefix V p a x) :
    recordsBefore d.site U f Q L τ u x := by
  intro I g y
  obtain ⟨l,e⟩ := (d.left _).mp m
  obtain ⟨_,h,rfl,z⟩ := lift_given d.it d.here d.left g l (earlier_prefix d.it l e) y
  have z₀ := h.weaker _ z _ ⟨l,((d.left _).mp r.1).1,i⟩
  have z₁ := h.weaker _ z _ ⟨l,((d.left _).mp (r.2.2.1.pair ft).2).1,j⟩
  obtain ⟨v,_,e₀⟩ := r.2.2.2 d.it.orderOn _ h z₀
  have x₁ := e₀ _ ⟨_,z₁,ft⟩ _ pr
  exact ⟨_,w.own_rows a₀ s v,before_visible (d := d) r.2.1 n g,
    (own_iff w.pick.1.c (v.inside _ x₁).1).mpr x₁⟩

theorem Reindex.tile_child [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    {d : Cross.Stage V P L T D₀ X Y γ'} {N' K' J' C' : V.obj}
    (o : Mounted d N' K' J' C')
    (r : preparedAt V P L A a Q X b N F) (n : namesRows V A f X N τ)
    (k₀ : boundedRows V A Y K) (k₁ : successorRows w.pick.1.c d R a τ K)
    (m₀ : V.mem u X) (i : V.atPair L u b) (j : V.atPair L u t)
    (ft : V.atPair F p t) (p₀ : V.mem p A) (p₁ : V.mem p P) :
    ∃ q z, V.mem q Y ∧ Bank13B2.Prefix V q γ' u ∧ V.atPair q γ' z ∧
      advanced V P L A Q N (V.succ a) R Y q K F := by
  obtain ⟨v,hv⟩ := prefix_exists V p (V.succ a)
  obtain ⟨x,hx⟩ := prefix_exists V p a
  have v₀ := w.basic.2.2.2.2.2.1 _ _ _ p₀ (w.basic.2.2.2.1 _ s.here a₀) hv
  have v₁ := (s.right _).mpr ⟨(s.it.projections.restrict _ s.next _ _ p₁ hv).1,prefix_early hv⟩
  have vx := below_prefix (fun _ m => (V.mem_succ _ _).mpr (.inl m)) hv hx
  have h : recordsBefore d.site U f Q L τ u x := w.tile_move (d := d) a₀ s.left r n m₀ i j ft hx
  obtain ⟨q,z,y,u',qz,c⟩ := w.tile_stage sys s m a₀ o m₀ v₀ v₁ vx h
  have sub := cut_inside d.left d.right (fun _ k => (V.mem_succ _ _).mpr (.inl k))
  have w' : boundedRows V A Y F := by
    intro w e
    obtain ⟨_,_,l,g,rfl⟩ := r.2.2.1 _ e
    exact ⟨_,_,l,sub _ g,rfl⟩
  suffices l : ∀ G, Generic (internalOrder d.it.orderOn) G → q ∈ G →
      current V P L A (V.succ a) R K F G ∧ agrees V Q N K G by
    exact ⟨q,z,y,u',qz,⟨y,k₀,w',fun _ _ g a => (l _ g a).1⟩,fun _ _ g a => (l _ g a).2⟩
  intro G g q'
  have u₀ := ((d.left _).mp m₀).1
  have q₀ := ((d.right _).mp y).1
  have u₁ := g.weaker _ q' _ ⟨q₀,u₀,(d.it.projections.restrict _ d.here _ _ q₀ u').2.1⟩
  have zg := g.weaker _ u₁ _ ⟨u₀,((d.left _).mp r.1).1,i⟩
  have tp : p ∈ projectedHit V F G :=
    ⟨_,g.weaker _ u₁ _ ⟨u₀,((d.left _).mp (r.2.2.1.pair ft).2).1,j⟩,ft⟩
  obtain ⟨l,J,_⟩ := r.2.2.2 d.it.orderOn _ g zg
  have vv := before_visible (d := d) (G := G) r.2.1 n (d.before g)
  obtain ⟨W⟩ := stock_exists (d.world g)
  obtain ⟨l',hit,eq⟩ := step_trace w.pick.1.c k₀ k₁ g vv W l
    (c g q' _ (w.own_rows a₀ s.left l) vv W)
  refine ⟨⟨l',J,?_⟩,?_⟩
  · intro p' h' v' hv'
    obtain ⟨_,_,_,_,un⟩ := J
    rw [(un _ h').trans (un _ tp).symm] at hv'
    exact prefix_eq hv hv' ▸ hit
  intro p' h'
  rw [← eq]
  exact ⟨fun i => ⟨i,h'⟩,fun i => i.1⟩

theorem Reindex.tile_screen [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    {d : Cross.Stage V P L T D₀ X Y γ'} {N' K' J' C' : V.obj}
    (o : Mounted d N' K' J' C')
    (r : preparedAt V P L A a Q X b N F) (n : namesRows V A f X N τ)
    (k₀ : boundedRows V A Y K) (k₁ : successorRows w.pick.1.c d R a τ K)
    (e : Rise.Restricted V L X B) :
    ∃ Z l, Screen V X B b Z ∧ V.Map l Z (Rise.Choices V T) ∧
      ∀ t, V.mem t Z → goodMove V P L T A Q N (V.succ a) R Y K F γ' t (V.app l t) := by
  let M : Presentation (internalOrder (cut_order d.it.orderOn d.left)) := ⟨X,B,fun _ => Iff.rfl,e⟩
  obtain ⟨_,h⟩ := goodMove_rel V P L T A Q N (V.succ a) R X Y K F γ'
  apply select_screen (graph_order M) (fun _ i => ((e _ _).mp i).1) r.1 h
  intro y y₀ l
  obtain ⟨G,g,r₁⟩ := generate (internalOrder d.it.orderOn) ((d.left _).mp y₀).1
  have hb := g.weaker _ r₁ _ ⟨g.valid _ r₁,((d.left _).mp r.1).1,((e _ _).mp l).2.2⟩
  obtain ⟨_,⟨p,p₁,p₀,⟨t,i,j⟩,_⟩,_⟩ := r.2.2.2 d.it.orderOn G g hb
  obtain ⟨u,u₁,v,h'⟩ := (d.before g).directed _ ⟨r₁,y₀⟩ _ ⟨i,(r.2.2.1.pair j).2⟩
  obtain ⟨q,z,q₁,u',qz,c⟩ := w.tile_child sys s m a₀ o r n k₀ k₁ u₁.2
    (v.trans ((M.edge _ _).mp l)).2.2 h'.2.2 j p₀ p₁
  have row := last_row d.it ((d.right _).mp q₁).1 u' qz
  exact ⟨u,z,u₁.2,(M.edge _ _).mpr v,choice_bound row,row,q,u',qz,c⟩

end IU13B2.Dyadic.InternalTree.Loom
