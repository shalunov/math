import RelayObservedOrder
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

theorem open_initial (s : Cross.Stage V P L T D₀ Q R a)
    (g : Generic (internalOrder s.it.orderOn) G)
    (W : Stock (s.world g)) (tab : DyadicTables T D₀ a s.site (s.before g) W)
    (c : Cut V P i X) (o : V.Ordinal i) (b : V.mem a i) (k : Visible e G₀ (segment V G X)) :
    OpenValues e G₀ a s.site (s.before g) W := by
  have l : V.sub R X := by
    intro p m
    obtain ⟨u,h⟩ := (s.right _).mp m
    refine (c p).mpr ⟨u,?_⟩
    intro y d
    exact ((V.mem_succ _ _).mp (h _ d)).elim (o.1 _ b _) fun e₀ => e₀ ▸ b
  have y : V.sub Q X := fun _ h => (c _).mpr
    ⟨((s.left _).mp h).1,fun _ t => o.1 _ b _ (((s.left _).mp h).2 _ t)⟩
  obtain ⟨H,z⟩ := visible_segment k Q
  have v : Visible e H (segment V G Q) := by
    intro t
    refine (z t).trans (exists_congr fun p => and_congr_left fun _ => ?_)
    exact ⟨fun w => ⟨w.1.1,w.2⟩,fun w => ⟨⟨w.1,y _ w.2⟩,w.2⟩⟩
  have q : Cut V X a Q := fun p => (s.left p).trans
    ⟨fun w => ⟨y p ((s.left _).mpr w),w.2⟩,fun w => ⟨((c _).mp w.1).1,w.2⟩⟩
  obtain ⟨j,r,_,_⟩ := embed_extension s.site (s.before g) v
  have z₀ := visible_cut e k z (fun _ h => h.2) q
  have t (x w) : readsBefore E G₀ (e.j a) (e.j x) w ↔ j.j ((s.before g).name x) = w :=
    (readsBefore.only z₀).trans (by rw [r])
  have eq : {x | observedAt E G₀ (e.j a) (j.j x)} = s.active g W := by
    ext x
    rw [observed_source s g W tab]
    constructor
    · rintro ⟨p,v',i₀,u,w⟩
      obtain ⟨p₀,m,rfl⟩ := (k _).mp i₀
      obtain ⟨v₀,rfl⟩ := original_end e u
      exact ⟨p₀,m.1,v₀,(e.graph _ _ _).mp u,j.inj _ _ ((t _ _).mp w)⟩
    rintro ⟨p,m,x',n,rfl⟩
    obtain ⟨p',w,d⟩ := keeps_cut s.it g (next_coord s.here) s.right a p x'
      ((V.mem_succ _ _).mpr (.inr rfl)) m n
    exact ⟨_,_,(k _).mpr ⟨_,⟨w.1,l _ w.2⟩,rfl⟩,(e.graph _ _ _).mpr d,(t _ _).mpr rfl⟩
  exact ⟨j,t,eq.symm ▸ s.active_generic g W tab⟩

end IU13B2.Dyadic.InternalTree.Loom
