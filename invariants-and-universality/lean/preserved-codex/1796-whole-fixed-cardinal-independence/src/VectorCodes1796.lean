import EnergyDefinite1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {W V F D B : M.obj}

/-- Finiteness with respect to the model's omega. -/
def HasFinitePart (M : ZFCModel.{0}) (ω W O x : M.obj) :=
  ∃ A n, M.mem n ω ∧ M.AtMost A n ∧ ∀ i, M.mem i W → ¬ M.mem i A → M.atPair x i O

def FiniteBank (M : ZFCModel.{0}) (W S O F : M.obj) :=
  ∀ x, M.mem x F ↔ M.Map x W S ∧
    ∃ A, FiniteSet M A ∧ ∀ i, M.mem i W → ¬ M.mem i A → M.app x i = O

theorem finite_bank (M : ZFCModel.{0}) (W S O : M.obj) : ∃ F, FiniteBank M W S O F := by
  obtain ⟨V,p⟩ := M.map_space W S
  obtain ⟨F,h⟩ := M.cut V (push M.omega (push W (M.env O)))
    (fun u => HasFinitePart M (u 1) (u 2) (u 3) (u 0)) (by unfold HasFinitePart; sets16410)
  change ∀ x, M.mem x F ↔ M.mem x V ∧ HasFinitePart M M.omega W O x at h
  refine ⟨F,?_⟩
  intro x
  rw [h,p]
  apply and_congr_right
  intro mx
  constructor
  · rintro ⟨A,n,hn,l,k⟩
    exact ⟨_,finite_of_le l hn,fun _ hi v => map_at mx (k _ hi v)⟩
  rintro ⟨A,⟨n,hn,l⟩,k⟩
  exact ⟨_,_,hn,small_of_equinum l,fun _ hi v => k _ hi v ▸ (mx.2 _ hi).2⟩

def Bank (s : ScalarSystem M) (W F : M.obj) := ∀ x, M.mem x F ↔ ∃ t : Vec s W, t.raw = x

theorem bank_exists (s : ScalarSystem M) (W : M.obj) : ∃ F, Bank s W F := by
  obtain ⟨F,h⟩ := finite_bank M W s.R s.Q
  refine ⟨F,fun x => (h _).trans ?_⟩
  exact ⟨fun k => ⟨⟨_,k.1,k.2⟩,rfl⟩,fun ⟨t,e⟩ => e ▸ ⟨t.map,t.fin⟩⟩

theorem Bank.contains (h : Bank s W F) (x : Vec s W) : M.mem x.raw F :=
  (h _).mpr ⟨_,rfl⟩

theorem vec_eq {x y : Vec s W} (e : x.raw = y.raw) : x = y := by
  cases x
  cases y
  cases e
  rfl

theorem thin_code (h : Bank s W F) (B : M.obj) :
    ∃ D, M.sub D F ∧ ∀ x : Vec s W, M.mem x.raw D ↔ Thin B x := by
  obtain ⟨D,d⟩ := M.cut F (push B (push W (M.env s.Q)))
    (fun u => ∀ A i j, M.mem A (u 1) → M.mem i (u 2) → M.mem j (u 2) →
      M.mem i A → M.mem j A → ¬ M.atPair (u 0) i (u 3) → ¬ M.atPair (u 0) j (u 3) → i = j)
    (by sets16410)
  change ∀ x, M.mem x D ↔ M.mem x F ∧ ∀ A i j, M.mem A B → M.mem i W → M.mem j W →
    M.mem i A → M.mem j A → ¬ M.atPair x i s.Q → ¬ M.atPair x j s.Q → i = j at d
  refine ⟨D,fun _ t => ((d _).mp t).1,?_⟩
  intro x
  rw [d,and_iff_right (h.contains x)]
  have eq (i) (hi : M.mem i W) : M.atPair x.raw i s.Q ↔ x.get i hi = 0 :=
    ⟨fun t => (x.get_eq hi).mpr (map_at x.map t),fun t => (x.get_eq hi).mp t ▸ (x.map.2 _ hi).2⟩
  exact ⟨fun p A g i j hi hj a b m n => p A i j g hi hj a b
    (fun f => m ((eq _ hi).mp f)) (fun f => n ((eq _ hj).mp f)),
    fun p A i j g hi hj a b m n => p A g i j hi hj a b
      (fun f => m ((eq _ hi).mpr f)) (fun f => n ((eq _ hj).mpr f))⟩

end IU1796.Lower
