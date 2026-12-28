import IU13BDownSelect

namespace IU13B.ModelBT.Wadge.Projective.Candidate.Down
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz IU11121.Hull
variable {M : ZFCModel.{0}} {D E F G H I J R S T U V A B C K L X Y W Z : M.obj}
  {a b c d e f g h i j k n m p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 1600000

def Reflects (M : ZFCModel.{0}) (T F : M.obj) (φ : Formula) :=
  ∀ X, M.sub X T → Paired M X → Stable M X F →
    ∀ e R, M.Map e M.omega X → M.InjOn e M.omega → M.Onto e M.omega X →
      (∀ i j, M.mem i M.omega → M.mem j M.omega →
        (M.atPair R i j ↔ M.mem (M.app e i) (M.app e j))) →
      ∀ a : Nat → M.obj, (∀ i, M.mem (a i) M.omega) →
        (Sat M M.omega (M.atPair R) a φ ↔ Sat M T M.mem (M.app e ∘ a) φ)

theorem skolem (M : ZFCModel.{0}) (T : M.obj) (φ : Formula) :
    ∃ F, Requests M T F ∧ Reflects M T F φ := by
  induction φ with
  | eq i j =>
    exact ⟨_,blank M T,fun _ _ _ _ _ _ _ inj _ _ _ u =>
      ⟨congrArg _,inj _ _ (u i) (u j)⟩⟩
  | mem i j =>
    exact ⟨_,blank M T,fun _ _ _ _ _ _ _ _ _ h _ u => h _ _ (u i) (u j)⟩
  | bot => exact ⟨_,blank M T,fun _ _ _ _ _ _ _ _ _ _ _ _ => Iff.rfl⟩
  | imp φ ψ l r =>
    obtain ⟨F,m,t⟩ := l
    obtain ⟨G,n,u⟩ := r
    obtain ⟨H,h,i,j⟩ := combine m n
    refine ⟨H,h,?_⟩
    intro X s p st e R me inj o d a ha
    rw [Sat,Sat]
    exact imp_congr (t X s p (fun _ v => st _ (i _ v)) e R me inj o d a ha)
      (u X s p (fun _ v => st _ (j _ v)) e R me inj o d a ha)
  | all φ ih =>
    obtain ⟨F,m,t⟩ := ih
    obtain ⟨f,mf,k⟩ := counter M T φ
    obtain ⟨H,h,i,j⟩ := add m mf
    refine ⟨H,h,?_⟩
    intro X s p st e R me inj o d a ha
    have step (b) (hb : M.mem b M.omega) :
        Sat M M.omega (M.atPair R) (push b a) φ ↔
        Sat M T M.mem (push (M.app e b) (M.app e ∘ a)) φ := by
      have eq : M.app e ∘ push b a = push (M.app e b) (M.app e ∘ a) := by
        funext n
        cases n <;> rfl
      rw [←eq]
      exact t X s p (fun _ v => st _ (i _ v)) e R me inj o d _
        (by rintro (_|n); exact hb; exact ha n)
    rw [Sat,Sat]
    refine ⟨?_,fun v b hb => (step b hb).mpr (v _ (s _ (me.2 _ hb).1))⟩
    intro u
    apply counter_example k s p (st _ j) _ (fun n => (me.2 _ (ha n)).1)
    intro y hy
    obtain ⟨b,hb,rfl⟩ := o y hy
    exact (step b hb).mp (u b hb)

def incl : Formula := .all (.imp (.mem 0 1) (.mem 0 2))

theorem ext (tr : M.isTrans T) (t : Reflects M T F incl)
    (s : M.sub X T) (p : Paired M X) (st : Stable M X F)
    (m : M.Map e M.omega X) (inj : M.InjOn e M.omega) (o : M.Onto e M.omega X)
    (d : ∀ i j, M.mem i M.omega → M.mem j M.omega →
      (M.atPair R i j ↔ M.mem (M.app e i) (M.app e j))) : Extensional M R := by
  have mono (i j) (hi : M.mem i M.omega) (hj : M.mem j M.omega)
      (a : ∀ k, M.mem k M.omega → M.atPair R k i → M.atPair R k j) :
      M.sub (M.app e i) (M.app e j) := by
    have h := (t X s p st e R m inj o d (push i (M.env j))
      (by rintro (_|n); exact hi; exact hj)).mp a
    change ∀ k, M.mem k T → M.mem k (M.app e i) → M.mem k (M.app e j) at h
    exact fun x u => h x (tr _ (s _ (m.2 _ hi).1) x u) u
  intro i j hi hj a
  exact inj _ _ hi hj (M.laws.ext _ _ fun k => ⟨mono i j hi hj (fun _ h => (a _ h).mp) k,
    mono j i hj hi (fun _ h => (a _ h).mpr) k⟩)

end IU13B.ModelBT.Wadge.Projective.Candidate.Down
