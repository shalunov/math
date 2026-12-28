import IU13BCandidateCollapse

namespace IU13B.ModelBT.Wadge.Projective.Candidate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
variable {M : ZFCModel.{0}} {D E F G H I J R S T U A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1500000

/-! The descending sequences prohibited here are the functions in
the given model. The failure of Foundation produces one via its own
choice and recursion, including when its natural numbers are nonstandard. -/
def Breaks (M : ZFCModel.{0}) (R b : M.obj) :=
  ∃ i, M.mem i M.omega ∧ ¬M.atPair R (M.app b (M.succ i)) (M.app b i)

theorem breaks_iff (M : ZFCModel.{0}) (R : M.obj) : Founded M R ↔
    ∀ b, M.Map b M.omega M.omega → Breaks M R b := by
  constructor
  · intro l b m
    obtain ⟨D,d⟩ := M.cut M.omega (M.env b)
      (fun s => ∃ i, M.atPair (s 1) i (s 0)) (by int16410)
    change ∀ j, M.mem j D ↔ M.mem j M.omega ∧ ∃ i, M.atPair b i j at d
    have u (i) (hi : M.mem i M.omega) := (d _).mpr ⟨(m.2 i hi).1,i,(m.2 i hi).2⟩
    obtain ⟨j,hj,min⟩ := l _ (fun _ v => ((d _).mp v).1) ⟨_,u _ M.laws.infinity.1.1⟩
    obtain ⟨_,i,q⟩ := (d j).mp hj
    have hi := (pair_domain m q).1
    refine ⟨i,hi,?_⟩
    rw [map_at m q]
    exact min _ (u _ (M.laws.infinity.1.2 _ hi))
  rintro h D d ⟨i,hi⟩
  apply Classical.byContradiction
  intro bad
  obtain ⟨L,l⟩ := M.relate D D (M.env R)
    (fun s => M.atPair (s 2) (s 1) (s 0)) (by int16410)
  obtain ⟨f,m,t⟩ := select l (fun j hj => by
    apply Classical.byContradiction
    intro no
    exact bad ⟨j,hj,fun k hk u => no ⟨k,hk,u⟩⟩)
  change ∀ j, M.mem j D → M.atPair R (M.app f j) j at t
  obtain ⟨b,mb,v⟩ := M.iterate m hi
  obtain ⟨k,hk,z⟩ := h b ⟨mb.1,fun _ w => ⟨d _ (mb.2 _ w).1,(mb.2 _ w).2⟩⟩
  rw [M.run_eval m mb v _ hk] at z
  exact z (t _ (mb.2 _ hk).1)

/-- Quantification runs over the specified internal carrier. -/
def Sat (M : ZFCModel.{0}) (D : M.obj) (r : M.obj → M.obj → Prop)
    (s : Nat → M.obj) : Formula → Prop
  | .eq i j => s i = s j
  | .mem i j => r (s i) (s j)
  | .bot => False
  | .imp φ ψ => Sat M D r s φ → Sat M D r s ψ
  | .all φ => ∀ x, M.mem x D → Sat M D r (push x s) φ

theorem interpret (c : CollapseOf M M.omega R f T) (inj : M.InjOn f M.omega)
    (φ : Formula) (s : Nat → M.obj) (hs : ∀ i, M.mem (s i) M.omega) :
    Sat M M.omega (M.atPair R) s φ ↔ Sat M T M.mem (M.app f ∘ s) φ := by
  induction φ generalizing s with
  | eq i j => exact ⟨congrArg (M.app f),inj _ _ (hs i) (hs j)⟩
  | mem i j => exact c.2.2.2 _ _ _ _ (hs i) (hs j) (c.1.2 _ (hs i)).2 (c.1.2 _ (hs j)).2
  | bot => exact Iff.rfl
  | imp φ ψ h k => exact imp_congr (h s hs) (k s hs)
  | all φ h =>
    have aux (i) (hi : M.mem i M.omega) :
        Sat M M.omega (M.atPair R) (push i s) φ ↔
        Sat M T M.mem (push (M.app f i) (M.app f ∘ s)) φ := by
      rw [h (push i s) (by rintro (_|j); exact hi; exact hs j)]
      have eq : M.app f ∘ push i s = push (M.app f i) (M.app f ∘ s) := by
        funext j
        cases j <;> rfl
      rw [eq]
    rw [Sat,Sat]
    constructor
    · intro v x hx
      obtain ⟨i,hi,e⟩ := c.2.1 x hx
      rw [←map_at c.1 e]
      exact (aux i hi).mp (v i hi)
    exact fun v i hi => (aux i hi).mpr (v _ (c.1.2 _ hi).1)

end IU13B.ModelBT.Wadge.Projective.Candidate
