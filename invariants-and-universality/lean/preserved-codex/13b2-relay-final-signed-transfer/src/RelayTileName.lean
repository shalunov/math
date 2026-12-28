import RelayInverseClock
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

theorem Reindex.tile_name [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    {d : Cross.Stage V P L T D₀ X Y γ'} {N' K' J' C' : V.obj}
    (o : Mounted d N' K' J' C') (b₀ : V.mem b X)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (pr : Bank13B2.Prefix V p a x)
    (r : recordsBefore d.site U f Q L τ b x)
    (t : targetList V A R L p B) :
    ∃ i, Construction.Row V T γ' b i ∧
      ∀ {I}, ∀ g : Generic (internalOrder (cut_order d.it.orderOn d.left)) I, b ∈ I →
      let e := checkInclusion d.site g
      coneTest (extension d.site g) (e.j A) (e.j U) (e.j R) (e.j L) (e.j a) (e.j f)
        (g.name τ) (g.name N') (g.name K') (e.j B) (g.name i) := by
  obtain ⟨θ,ρ,y⟩ := cone_signature d.site A U R L a f τ N' K' B
  have h : offersOn d b θ ρ := by
    intro G g k
    have : Countable (d.world g).obj := extension_countable d.site (d.before g)
    obtain ⟨W⟩ := stock_exists (d.world g)
    obtain ⟨M,n,l,table,_⟩ := o.evaluated g W
    obtain ⟨_,u,v,z⟩ := r (d.before g) ⟨k,b₀⟩
    obtain ⟨v',c⟩ := w.has_cone s m a₀ u v p₀ p₁ pr z W t M
    obtain ⟨i,j,rfl⟩ := table.full _ ((M.edge _ _).mp c.choose_spec.choose_spec.choose_spec.2.2.1).1
    refine ⟨_,j,(y _ _).mpr ?_⟩
    rw [n,l]
    exact c
  obtain ⟨i,u,v⟩ := one_offer sys d b₀ θ ρ h
  exact ⟨_,u,fun g z => (y _ _).mp (v g z)⟩

theorem Reindex.tile_stage [Countable V.obj]
    (w : Reindex V P L k χ H A U f D forms) (sys : System V P L T D₀ φ ψ)
    (s : Cross.Stage V P L T D₀ Q R a) (m : Mounted s N₀ Y₀ U₀ S₀) (a₀ : V.mem a A)
    {d : Cross.Stage V P L T D₀ X Y γ'} {N' K' J' C' : V.obj}
    (o : Mounted d N' K' J' C') (b₀ : V.mem b X)
    (p₀ : V.mem p A) (p₁ : V.mem p R) (pr : Bank13B2.Prefix V p a x)
    (r : recordsBefore d.site U f Q L τ b x) :
    ∃ q i, V.mem q Y ∧ Bank13B2.Prefix V q γ' b ∧ V.atPair q γ' i ∧
      ∀ {G}, ∀ g : Generic (internalOrder d.it.orderOn) G, q ∈ G →
      ∀ I, LocalFilter V (V.app f Q) (V.app f L) U I →
        Visible (checkInclusion d.site (d.before g)) ((d.before g).name τ) I →
      ∀ W : Stock (d.world g),
      let J := raisedFilter V A R L a (pullLocal V A f I) (d.world g)
        (localValue (checkInclusion d.site (d.before g)) ((d.before g).name τ) f) (d.active g W)
      followsAt V A U f Q R L p (pullLocal V A f I) J := by
  obtain ⟨_,t⟩ := targets_exist V A R L p
  obtain ⟨i,c,k⟩ := w.tile_name sys s m a₀ o b₀ p₀ p₁ pr r t
  obtain ⟨z,y,l,b',n⟩ := append_value d.it d.here ((d.left _).mp b₀).1 ((d.left _).mp b₀).2 c
  have z₀ := (d.right _).mpr ⟨y,l⟩
  refine ⟨z,i,z₀,b',n,?_⟩
  intro G g q' I h v W J
  obtain ⟨M,cn,ck,tb,link,bf,rest⟩ := o.evaluated g W
  obtain ⟨b₁,j⟩ := (link _ _ z₀ b').mp ⟨q',z₀⟩
  have hr := k (d.before g) b₁
  rw [cn,ck] at hr
  have : Countable (d.world g).obj := extension_countable d.site (d.before g)
  have pv := local_view w.pick w.high s a₀ w.prod h v
  have tc := ((cone_correct w.pick.1.c pv.visible t M).mp hr).2 bf (j _ n)
  exact (w.follows s a₀ h v p₀ p₁ tc).1

end IU13B2.Dyadic.InternalTree.Loom
