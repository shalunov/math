import IU13BTowerSound

namespace IU13B1.Towers
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B.ModelBT.Wadge.Rank IU13B.ModelBT.Wadge.Rank.Height
variable {M : ZFCModel.{0}}
variable {X Y U V F H W I A B C E D P R S T J L Q Z : M.obj}
variable {d k r s t b x y a z i j n h e u v w f g p q α β δ κ μ : M.obj}
set_option maxHeartbeats 3000000

open IU13B1.Large IU13B1.Derived
variable {b₀ a₀ R₀ X₀ A₀ f₀ : M.obj}

open IU13B1.Projection IU16410.ZFCModel.Bank13B2 IU13B2.Dyadic.Fragment
variable {m Z₀ R₁ X₁ g₀ t₀ Y₀ E₀ ν : M.obj}

open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree
variable {π T₀ ρ s₀ i₀ k₀ p₀ : M.obj}


theorem Index.accept (z : Index M F d π κ μ P L) (v₀ : real M ρ)
    (a : Fits M F d ρ x P L) : Accept M F d π ρ x κ μ := by
  intro n hn A s Q R p r
  obtain rfl : Q = P := M.laws.ext _ _ (fun _ => (p _).trans (z.1 _).symm)
  exact (z.2 _ _ _ v₀ (fun _ b => ((s _).mp b).1) (fun _ b => ((r _).mp b).1)).mp
    (a _ hn _ _ s r)

theorem Sequence.thread (a : Sequence M F d π ρ κ μ P S i ν)
    (m₀ : M.Map d F M.omega) (di : M.InjOn d F) (z : Index M F d π κ μ P L)
    (v₀ : real M ρ) (c : Complete M F ρ κ P L) : Threaded M F P κ i ν := by
  intro j q e
  apply c i j a.1 q
  intro n b
  exact ⟨bound (a.2.2 _ b).1 m₀ di,(z.2 _ _ _ v₀
    ((M.laws.power_spec _ _).mp (a.1.2 _ b).1) ((M.laws.power_spec _ _).mp (q.2 _ b).1)).mpr
      ((((a.2.2 _ b).2 _).mp (e _ b)).2)⟩

theorem realize_diagram (a : Sequence M F d π ρ κ μ P S i ν)
    (m₀ : M.Map d F M.omega) (p : M.Product F κ P)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (q : Accept M F d π ρ x κ μ)
    (t : M.Product M.omega (M.power P) T) (no : ¬ Drops M κ P T i ν) :
    ∃ f, M.Map f F κ ∧ Diagram M d π ρ F f := by
  obtain ⟨T',E,l⟩ := levels M i d π ρ κ P
  obtain rfl : T' = T := M.laws.ext _ _ (fun _ => (l.1 _).trans (t _).symm)
  exact Classical.byContradiction (fun bad => no (drop l a m₀ o u₀ p q bad))

theorem solovay (a : Sequence M F d π ρ κ μ P S i ν)
    (m₀ : M.Map d F M.omega) (di : M.InjOn d F) (z : Index M F d π κ μ P L)
    (o : M.Ordinal κ) (u₀ : Ultra M κ μ) (l : Normal M κ μ) (w₀ : M.mem M.omega κ)
    (v₀ : real M ρ) (q : Fits M F d ρ x P L) (t : M.Product M.omega (M.power P) T) :
    (Complete M F ρ κ P L ↔ ¬ Drops M κ P T i ν) ∧
    (Threaded M F P κ i ν ↔ ¬ Drops M κ P T i ν) ∧
    ((∃ f, M.Map f F κ ∧ Diagram M d π ρ F f) ↔ ¬ Drops M κ P T i ν) := by
  have b := realize_diagram a m₀ z.1 o u₀ (z.accept v₀ q) t
  have r : (∃ f, M.Map f F κ ∧ Diagram M d π ρ F f) → Complete M F ρ κ P L :=
    fun ⟨_,e,k⟩ => z.complete v₀ (stable o u₀ l w₀ e k)
  have c := a.thread m₀ di z v₀
  have d₀ := no_drop a z.1 t
  exact ⟨⟨fun y => d₀ (c y),fun y => r (b y)⟩,
    ⟨d₀,fun y => c (r (b y))⟩,⟨fun y => d₀ (c (r y)),b⟩⟩

end IU13B1.Towers
