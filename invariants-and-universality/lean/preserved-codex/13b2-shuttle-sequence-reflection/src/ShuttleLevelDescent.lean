import ShuttleUniformLevel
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

variable {Γ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}

theorem UniformLevel.descend (w : UniformLevel V X i n m) (e : Inclusion V E)
    {t' : E.obj} (h : bothSigns E (e.j n) (e.j m) t' E.omega)
    (c : Count V n) (d : Count V m) :
    ∃ t, bothSigns V n m t V.omega := by
  obtain ⟨U,a,v⟩ := count_union c d
  obtain ⟨R,r⟩ := V.relate U U (V.env U) (fun s => s 0 = s 1) (by int16410)
  obtain ⟨g,s,z⟩ := select r (fun _ l => ⟨_,l,rfl⟩)
  change ∀ x, V.mem x U → x = V.app g x at z
  have b : Band V U X g i := by
    refine ⟨a,w.1,w.2.1,?_⟩
    intro x u
    obtain ⟨L,K,R,f,l,t⟩ := w.2.2 _ ((v _).mp u)
    refine ⟨L,K,R,f,t,fun y => ⟨fun k => (map_at s k).symm.trans ((z x u).symm.trans l),?_⟩⟩
    intro k
    rw [k,←l]
    exact Eq.mp (congrArg (V.atPair g x) (z x u).symm) (s.2 x u).2
  have q (x) (u : V.mem x U) : V.mem x n ↔ testPoint E (e.j (V.app g x)) t' := by
    rw [←z x u]
    refine ⟨fun k => h.2.1 _ ((e.mem _ _).mpr k),?_⟩
    intro k
    exact ((v _).mp u).resolve_right fun j => h.2.2 _ ((e.mem _ _).mpr j) k
  obtain ⟨t,y,l⟩ := b.down s e ((E.laws.power_spec _ _).mpr h.1) q
  refine ⟨t,(V.laws.power_spec _ _).mp y,?_,?_⟩
  · intro x k
    have u := (v _).mpr (.inl k)
    simpa only [←z x u] using (l _ u).mp k
  intro x k p
  have u := (v _).mpr (.inr k)
  apply h.2.2 _ ((e.mem _ _).mpr k)
  have eq := (q x u).symm.trans (l x u)
  rw [←z x u] at eq
  exact eq.mpr p

end IU13B2.Dyadic.InternalTree.Loom
