import IU13BTowerHeight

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


theorem ordinal_ranking (V : ZFCModel.{0}) (T E : V.obj) (h : ¬∃ b, Branch V T E b) :
    ∃ θ f, V.Ordinal θ ∧ IU13B2.Dyadic.InternalTree.Rank V T E θ f := by
  obtain ⟨R,f,v₀⟩ := (ranking V T E).mp h
  obtain ⟨θ,g,o,m₀,p⟩ := ordinal_map V R
  obtain ⟨u₀,w₀,z⟩ := compose v₀.1 m₀
  refine ⟨θ,u₀,o,w₀,?_⟩
  intro x y hx hy i
  rw [z.equal v₀.1 m₀ w₀ hy,z.equal v₀.1 m₀ w₀ hx]
  exact p _ _ (v₀.1.2 _ hx).1 (v₀.1.2 _ hy).1 (v₀.2 _ _ hx hy i)

def Drops (M : ZFCModel.{0}) (κ P T i ν : M.obj) :=
  ∃ θ f j, M.Ordinal θ ∧ M.Map f T θ ∧ M.Map j M.omega (M.power (M.power P)) ∧
    (∀ n, M.mem n M.omega → M.mem (M.app j n) (M.app ν n)) ∧
    ∀ n, M.mem n M.omega → ∀ h g, M.Map h (M.app i n) κ → M.Map g (M.app i (M.succ n)) κ →
      M.sub h g → M.mem g (M.app j (M.succ n)) →
        M.mem (M.app f (M.ordered (M.succ n) g)) (M.app f (M.ordered n h))

theorem Sequence.next (a : Sequence M F d π ρ κ μ P S i ν) (b : M.mem n M.omega) :
    M.sub (M.app i n) (M.app i (M.succ n)) := by
  intro x hx
  obtain ⟨e,y,z,l⟩ := ((a.2.2 _ b).1 _).mp hx
  exact ((a.2.2 _ (M.laws.infinity.1.2 _ b)).1 _).mpr ⟨e,y,z,(M.mem_succ _ _).mpr (.inl l)⟩

theorem Sequence.typed (a : Sequence M F d π ρ κ μ P S i ν)
    (p : M.Product F κ P) (t : M.Product M.omega (M.power P) T) (b : M.mem n M.omega)
    (m₀ : M.Map g (M.app i n) κ) : M.mem (M.ordered n g) T := by
  refine (t _).mpr ⟨_,_,b,(M.laws.power_spec _ _).mpr ?_,rfl⟩
  intro q hq
  obtain ⟨y,z,rfl⟩ := m₀.1 _ hq
  exact (p _).mpr ⟨_,_,(((a.2.2 _ b).1 _).mp z).1,(m₀.2 _ z).1,rfl⟩

end IU13B1.Towers
