import IU844Round
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 2200000
set_option maxRecDepth 7800


noncomputable def rad (k : Num A) := k+k+1
theorem rad_next (k : Num A) : rad (k+1) = rad k+1+1 := by unfold rad; ac_rfl
theorem rad_mono (h : i ≤ j) : rad i ≤ rad j := add_le_add_left (add_le_add h h) _

def Radius (w i k : M) : Prop := ∃ a, a ∈ᵐ w ∧ NAdd i i a ∧ Succ a k

theorem FO.radius (w : M) : Internal₂ (Radius w) := by
  intro α i k hi hk
  unfold Radius
  repeat' first | apply FO.add | apply FO.succ | in_step

theorem radius_eq (i : Num A) (k : M) : Radius A.w i.val k ↔ k = (rad i).val := by
  constructor
  · rintro ⟨a,aw,h,sk⟩
    have e := Num.add_eq i i ⟨a,aw⟩ h
    have s := Num.succ (i+i)
    rw [e] at s
    unfold rad
    rw [e]
    exact A.zf.succUnique sk s
  · rintro rfl
    exact ⟨_,(i+i).mem,Num.add i i,Num.succ (i+i)⟩

def WordSchedule (A : Arithmetic M) (μ : M) : Prop :=
  Maps μ A.w A.w ∧ ∀ i : Num A, App μ i.val (rad (i+1)).val

theorem schedule (A : Arithmetic M) : ∃ μ, WordSchedule A μ := by
  let P := fun k v => ∃ j, Succ k j ∧ Radius A.w j v
  have dp : Internal₂ P := by
    intro α k v hk hv
    unfold P
    repeat' first | apply FO.succ | apply FO.radius | in_step
  have iff : ∀ (i : Num A) v, P i.val v ↔ v = (rad (i+1)).val := by
    intro i v
    constructor
    · rintro ⟨j,sj,r⟩
      obtain rfl := A.zf.succUnique sj (Num.succ i)
      exact (radius_eq (i+1) v).1 r
    · exact fun e => ⟨_,Num.succ i,(radius_eq (i+1) v).2 e⟩
  have tot : ∀ k, k ∈ᵐ A.w → ∃! v, P k v := by
    intro k hk
    let i : Num A := ⟨k,hk⟩
    exact ⟨_,(iff i _).2 rfl,fun v h => (iff i v).1 h⟩
  obtain ⟨μ,m,r⟩ := A.zf.graphOf _ _ dp tot
  refine ⟨μ,⟨m,?_⟩,fun i => (r _ _).2 ⟨i.mem,(iff i _).2 rfl⟩⟩
  intro k v kw h
  obtain rfl := (iff ⟨k,kw⟩ v).1 ((r k v).1 h).2
  exact (rad ((⟨k,kw⟩ : Num A)+1 : Num A)).mem

theorem rad_four (e : B * pow2 (rad n) = pow2 N)
    (f : i * pow2 (rad (n+1)) = pow2 N) : B = i+i+(i+i) := by
  apply Num.cancelPow (k := rad n)
  rw [e,← f,rad_next,pow2_next,pow2_next,mul_add,mul_add,add_mul,add_mul]

end IU844
