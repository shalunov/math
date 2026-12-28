import RelayGround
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

theorem NameSlice.old_step (h : NameSlice M H A U f forms G)
    (vis : Visible e G₀ (ownFilter V A f G)) (k : keepsChecks V H A)
    (p : V.mem M.carrier A) (m : V.mem x A) (n : V.mem a A) (j : Checked V M.carrier x a)
    (ih : ∀ y b, V.mem y x → V.mem y A → V.mem b A → Checked V M.carrier y b →
      localValue e G₀ f b = collapsed e f y) : localValue e G₀ f a = collapsed e f x := by
  obtain ⟨T,g,w⟩ := j
  obtain ⟨_,down,up⟩ := k _ p
  apply E.laws.ext
  intro z
  rw [localValue,Rise.interpret_iff,collapse_members h.c e m]
  constructor
  · rintro ⟨u,b,rfl⟩
    obtain ⟨i,r,rfl⟩ := (collapse_cover h.c e).mp
      (Read.stays (trans_image e h.c.transitive) ((collapse_cover h.c e).mpr ⟨_,n,rfl⟩) b)
    obtain ⟨q,_,v⟩ := (collapse_live h.c vis h.gen n r).mp b
    obtain ⟨y,d,l⟩ := (g _ _ w).2 _ _ v
    obtain ⟨y',u,i₀,j₀⟩ := up _ _ m r ⟨y,h.sub _ (h.c.hull.inside _ m) _ d,d,T,g,l⟩
    exact ⟨_,u,i₀,(ih _ _ i₀ u r j₀).symm⟩
  rintro ⟨y,u,l,rfl⟩
  obtain ⟨q,d⟩ := h.gen.inhabited
  obtain ⟨q₀,q₁⟩ := h.gen.inside _ d
  obtain ⟨i,b,j⟩ := (g _ _ w).1 _ l
  have i₀ := (Fragment.components h.sub (h.sub _ (h.c.hull.inside _ n) _ (j _ q₁))).1
  obtain ⟨i',i₁,b',j'⟩ := down h.c.hull.pairs _ _ _ n u q₀ ⟨_,i₀,⟨T,g,b⟩,j _ q₁⟩
  exact ⟨_,(collapse_live h.c vis h.gen n i₁).mpr ⟨_,d,j'⟩,ih _ _ l u i₁ b'⟩

theorem collapsed_label_table (d : Collapse V H A U f forms) (P : V.obj) :
    ∃ R, ∀ x a, V.mem x A → V.mem a A →
      (V.atPair R (V.app f x) (V.app f a) ↔ Checked V P x a) := by
  obtain ⟨R,r⟩ := V.relate U U (push A (push f (V.env P)))
    (fun s => ∃ x a, V.mem x (s 2) ∧ V.mem a (s 2) ∧ V.atPair (s 3) x (s 0) ∧
      V.atPair (s 3) a (s 1) ∧ Checked V (s 4) x a)
    (by repeat first | apply dChecked | apply D.some | apply D.both | apply D.atom | apply D.atPair)
  refine ⟨R,fun x a m n => (r.2 _ _ (d.maps.1.2 _ m).1 (d.maps.1.2 _ n).1).trans ?_⟩
  constructor
  · rintro ⟨i,j,u,v,z,y,w⟩
    have x₀ := d.injective _ _ u m (map_at d.maps.1 z)
    have a₀ := d.injective _ _ v n (map_at d.maps.1 y)
    exact x₀ ▸ a₀ ▸ w
  exact fun j => ⟨_,_,m,n,(d.maps.1.2 _ m).2,(d.maps.1.2 _ n).2,j⟩

end IU13B2.Dyadic.InternalTree.Loom
