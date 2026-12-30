import RelayLineStride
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

theorem stride.segment (h : stride V V.omega V.empty k a)
    (m : V.mem n V.omega) : V.sub n (V.app a n) ∧
      (∀ i, V.mem i n → V.mem (V.app a i) (V.app a n)) ∧
      (∀ j, V.mem j (V.app a n) → V.mem j k ∨ ∃ i, V.mem i n ∧ V.app a i = j) := by
  let P (n u) := V.sub n u ∧ (∀ i y, V.mem i n → V.atPair a i y → V.mem y u) ∧
    (∀ j, V.mem j u → V.mem j k ∨ ∃ i, V.mem i n ∧ V.atPair a i j)
  have r : ∀ i, V.mem i V.omega → ∃ u, V.atPair a i u ∧ P i u := by
    refine V.induct (push a (V.env k)) (fun s => ∃ u, V.atPair (s 1) (s 0) u ∧ V.sub (s 0) u ∧
      (∀ i y, V.mem i (s 0) → V.atPair (s 1) i y → V.mem y u) ∧
      ∀ j, V.mem j u → V.mem j (s 2) ∨ ∃ i, V.mem i (s 0) ∧ V.atPair (s 1) i j)
      (by int16410) ?_ ?_
    · exact ⟨_,h.2.1,fun _ i => (V.laws.empty_spec _ i).elim,fun _ _ i => (V.laws.empty_spec _ i).elim,
        fun _ i => .inl i⟩
    intro i v b
    change ∃ u, V.atPair a i u ∧ P i u at b
    obtain ⟨u,p,q,z,w⟩ := b
    change ∃ u, V.atPair a (V.succ i) u ∧ P (V.succ i) u
    obtain ⟨_,e,rfl⟩ := h.2.2 _ _ _ p rfl
    refine ⟨_,e,?_,?_,?_⟩
    · intro x l
      rcases (V.mem_succ _ _).mp l with d|rfl
      · exact (V.mem_succ _ _).mpr (.inl (q _ d))
      have j := (pair_domain h.map p).2
      rcases V.omega_ord.2.2 _ _ v j with d|d|d
      · exact (V.mem_succ _ _).mpr (.inr d)
      · exact (V.mem_succ _ _).mpr (.inl d)
      exact (not_self (q _ d)).elim
    · intro x y t b
      rcases (V.mem_succ _ _).mp t with d|rfl
      · exact (V.mem_succ _ _).mpr (.inl (z _ _ d b))
      exact (V.mem_succ _ _).mpr (.inr ((map_at h.map b).symm.trans (map_at h.map p)))
    intro j l
    rcases (V.mem_succ _ _).mp l with d|rfl
    · exact (w _ d).imp_right fun ⟨x,b,c⟩ => ⟨x,(V.mem_succ _ _).mpr (.inl b),c⟩
    exact .inr ⟨_,end_mem _ _,p⟩
  obtain ⟨_,p,q,z,w⟩ := r _ m
  rw [map_at h.map p]
  exact ⟨q,fun _ u => z _ _ u (h.map.2 _ (V.omega_ord.1 _ m _ u)).2,
    fun _ u => (w _ u).imp_right fun ⟨_,b,j⟩ => ⟨_,b,map_at h.map j⟩⟩

theorem stride.range (h : stride V V.omega V.empty k a) (m : V.mem j V.omega)
    (w : ¬V.mem j k) : ∃ i, V.mem i V.omega ∧ V.app a i = j := by
  have p := V.laws.infinity.1.2 _ m
  have d := h.segment p
  obtain ⟨_,u,v⟩ := (d.2.2 _ (d.1 _ (end_mem _ _))).resolve_left w
  exact ⟨_,V.omega_ord.1 _ p _ u,v⟩

theorem stride.ge (h : stride V V.omega V.empty k a) (m : V.mem n V.omega) : ¬V.mem (V.app a n) k := by
  rw [←h.start]
  rcases V.omega_ord.2.2 _ _ V.laws.infinity.1.1 m with rfl|v|v
  · exact fun t => not_self t
  · exact fun t => not_self (InternalTree.left (h.map.2 _ m).1 ((h.segment m).2.1 _ v) _ t)
  exact (V.laws.empty_spec _ v).elim

end IU13B2.Dyadic.InternalTree.Loom
