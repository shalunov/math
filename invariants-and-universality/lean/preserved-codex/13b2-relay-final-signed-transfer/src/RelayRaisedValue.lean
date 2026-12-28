import RelayScoped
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

theorem passed_visibility (v : Visible e G₀ G)
    (j : Inclusion E W₀) (d : Inclusion V W₀) (eq : ∀ x, j.j (e.j x) = d.j x) :
    Visible d (j.j G₀) G := by
  intro y
  rw [j.members]
  constructor
  · rintro ⟨k,m,rfl⟩
    obtain ⟨x,h,rfl⟩ := (v _).mp m
    exact ⟨_,h,(eq _).symm⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨_,(v _).mpr ⟨_,h,rfl⟩,eq _⟩

theorem scoped_values (c : Collapse V H A U f forms)
    (j : Inclusion E W₀) (d : Inclusion V W₀) (eq : ∀ x, j.j (e.j x) = d.j x)
    {F : Set E.obj} {Y : W₀.obj} (m : Visible j Y F) (G₀ : E.obj) :
    InternalTrace d A {i | localValue e G₀ f i ∈ F} := by
  obtain ⟨R,v,u⟩ := Read.evaluate (trans_image e c.transitive) G₀
  obtain ⟨Z,z⟩ := W₀.cut (d.j A) (push (d.j f) (push (j.j v) (W₀.env Y)))
    (fun r => ∃ x y, W₀.atPair (r 1) (r 0) x ∧ W₀.atPair (r 2) x y ∧ W₀.mem y (r 3))
    (by int16410)
  refine ⟨_,fun i a => (z _).trans ?_⟩
  have k := (collapse_cover c e).mpr ⟨_,a,rfl⟩
  have h : W₀.atPair (j.j v) (d.j (V.app f i)) (j.j (localValue e G₀ f i)) := by
    rw [← eq,j.graph]
    have l := (u.map.2 _ k).2
    rw [show E.app v (collapsed e f i) = localValue e G₀ f i from
      (interprets _ _ _).choose_spec _ _ _ u k] at l
    exact l
  constructor
  · rintro ⟨_,x,y,b,p,q⟩
    have hx : W₀.app (d.j f) (d.j i) = x := map_at (lift_map d c.maps.1) b
    rw [lift_app d c.maps.1 a] at hx
    rw [← hx] at p
    have hy := (map_at (lift_map j u.map) p).symm.trans (map_at (lift_map j u.map) h)
    rw [hy] at q
    exact (visible_read j m _).mp q
  exact fun s => ⟨(d.mem _ _).mpr a,_,_,(d.graph _ _ _).mpr (c.maps.1.2 _ a).2,h,
    (visible_read j m _).mpr s⟩

theorem PrefixView.next_visible
    (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (j : Inclusion E W₀) (d : Inclusion V W₀) (eq : ∀ x, j.j (e.j x) = d.j x)
    {F : Set E.obj} {Y : W₀.obj} (m : Visible j Y F) :
    ∃ Z, Visible d Z (ownFilter V A f (raisedFilter V A R L a G E (localValue e G₀ f) F)) :=
  own_filter_object v.w.c d (envelope_scoped (active_scoped d
    (uncollapse_visible v.w.c (passed_visibility v.visible j d eq))
    (scoped_values v.w.c j d eq m G₀) R a) (fun _ h => h.1) R L)

end IU13B2.Dyadic.InternalTree.Loom
