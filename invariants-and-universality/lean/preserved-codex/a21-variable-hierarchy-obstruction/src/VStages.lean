import VCrops

/-! Exact bounds for the visible subgroup and detection from its action. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History


variable (T : Trees) {n t : ℕ}

theorem eventual_level (t : ℕ) (g : Branch.Vector) :
    Level T t g ↔ ∀ᶠ n in atTop, present T n t g := by
  rw [level_iff]
  constructor
  · rintro ⟨N,hN⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    exact visible_mono T (hn.trans (((active_increasing T).id_le n).trans (Nat.le_succ _))) hN
  · intro h
    obtain ⟨n,hn⟩ := h.exists
    exact ⟨_,hn⟩

theorem eventual_rank (d : ℕ) : ∀ᶠ n in atTop, d ≤ rank T n := by
  filter_upwards [eventually_ge_atTop (born T d)] with n hn
  exact (born_iff T d n).mp hn

def groupVector (n t : ℕ) (g : {g // present T n t g}) (i : Fin n) :=
  g.val (label T i.val)

theorem group_inj (n t : ℕ) : Injective (groupVector T n t) := by
  intro g h he
  apply Subtype.ext
  ext u
  by_cases hu : u ∈ seen (cut (bits T) (active T n+1)) t
  · obtain ⟨_,i,hi,rfl⟩ := (observed_at T n t u).mp hu
    exact congrFun he ⟨i,hi⟩
  · rw [Finsupp.notMem_support_iff.mp (fun hp => hu (g.property hp)),
      Finsupp.notMem_support_iff.mp (fun hp => hu (h.property hp))]

theorem group_bound (n t : ℕ) :
    Finite {g // present T n t g} ∧ Nat.card {g // present T n t g} < 2^Scale.E n := by
  refine ⟨Finite.of_injective _ (group_inj T n t),?_⟩
  have hb := Nat.card_le_card_of_injective _ (group_inj T n t)
  rw [Nat.card_eq_fintype_card (α := Fin n → ZMod 2),Fintype.card_fun,Fintype.card_fin,ZMod.card] at hb
  cases n with
  | zero => exact hb.trans_lt (by decide : 2^0 < 2^3)
  | succ n => exact hb.trans_lt ((le_max_right _ _).trans_lt (Scale.separation_parameters n).2.2.2.2.1)

theorem detect_move (h : t+1 ≤ rank T n) {g f : Branch.Vector}
    (hg : present T n t g) (hf : present T n t f) (q : Q T h)
    (he : move T h g q = move T h f q) : g = f := by
  have hv := congrArg (expose T h) he
  rw [move_view,move_view] at hv
  have hm : mask T n (t+1) g = mask T n (t+1) f := add_left_cancel hv
  have hs : sample T n (rho t g) = sample T n (rho t f) := congrFun hm (Fin.last t)
  rw [rho_same hg,rho_same hf] at hs
  suffices (⟨g,hg⟩ : {g // present T n t g}) = ⟨f,hf⟩ from congrArg Subtype.val this
  apply group_inj T n t
  funext i
  have hp := congrFun hs (i.castLE (room n).le)
  simpa only [sample,groupVector,Fin.val_castLE,i.isLt,ite_true] using hp

end ToralAbC.Nested.Variable
