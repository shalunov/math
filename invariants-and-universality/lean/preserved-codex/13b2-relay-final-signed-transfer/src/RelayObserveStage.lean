import RelayRecordSegment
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
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem observed_source (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G)
    (W : Stock (s.world g)) (tab : DyadicTables T D₀ a s.site (s.before g) W)
    (y : (s.world g).obj) :
    y ∈ s.active g W ↔ ∃ p ∈ G, ∃ v, V.atPair p a v ∧ (s.before g).name v = y := by
  constructor
  · intro i
    obtain ⟨v,⟨p,z,h⟩,eq⟩ := tab.full _ ((s.active_generic g W tab).valid _ i)
    obtain ⟨m,t⟩ := (s.left _).mp z.2
    obtain ⟨q,l,r,b,c⟩ := append_value s.it s.here m t h
    have q₀ := (s.right _).mpr ⟨l,r⟩
    have e := ((s.it.conditions _).mp l).1.2.1
    have y₀ : q ∈ segment V G R := by
      apply (s.successor_test g W tab q₀ b).mpr
      refine ⟨z,?_⟩
      intro u k
      rw [e _ _ _ k c,eq]
      exact i
    exact ⟨q,y₀.1,v,c,eq⟩
  rintro ⟨p,m,v,u,rfl⟩
  obtain ⟨q,t,k⟩ := keeps_cut s.it g (next_coord s.here) s.right a p v
    ((V.mem_succ _ _).mpr (.inr rfl)) m u
  exact s.active_name g W tab t k

theorem observed_stage (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G)
    (W : Stock (s.world g)) (tab : DyadicTables T D₀ a s.site (s.before g) W)
    (k : Visible e G₀ G) :
    ∃ h : Inclusion (s.world g) E,
      (∀ x, h.j ((checkInclusion s.site (s.before g)).j x) = e.j x) ∧
      (∀ x y, readsBefore E G₀ (e.j a) (e.j x) y ↔ h.j ((s.before g).name x) = y) ∧
      ∀ y, observedAt E G₀ (e.j a) y ↔ ∃ x ∈ s.active g W, h.j x = y := by
  obtain ⟨H,d⟩ := visible_segment k Q
  obtain ⟨h,l,w,_⟩ := embed_extension s.site (s.before g) d
  have u := visible_cut e k d (fun _ m => g.valid _ m) s.left
  have r (x y) : readsBefore E G₀ (e.j a) (e.j x) y ↔ h.j ((s.before g).name x) = y :=
    (readsBefore.only u).trans (by rw [l])
  refine ⟨h,w,r,?_⟩
  intro y
  constructor
  · rintro ⟨p,v,i,t,b⟩
    obtain ⟨p₀,m,rfl⟩ := (k _).mp i
    obtain ⟨v₀,rfl⟩ := original_end e t
    exact ⟨_,(observed_source s g W tab _).mpr ⟨_,m,v₀,(e.graph _ _ _).mp t,rfl⟩,(r _ _).mp b⟩
  rintro ⟨x,t,rfl⟩
  obtain ⟨p,m,v,n,rfl⟩ := (observed_source s g W tab _).mp t
  exact ⟨_,_,(k _).mpr ⟨_,m,rfl⟩,(e.graph _ _ _).mpr n,(r _ _).mpr rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
