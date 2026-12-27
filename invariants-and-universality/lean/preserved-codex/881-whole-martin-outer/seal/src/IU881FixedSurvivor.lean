import IU881VoteWindow
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc mul_one one_mul
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
open IU821FO (Level InCyl Cyl cyl_eq own agreeCyl pow size slice Region Local OpenAt)
open IU863.Labels
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 4400000
set_option maxRecDepth 5100
variable {G B μ E X Y Z F L R T : M.obj} {p x z : Real M} {a n w k h l b : N M} {U : Real M}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M)
open Masking Vote

theorem fixed_survivor (p : NativeFair M μ) (e : smallWindow M μ U (sixth M))
    {V : Real M} (g : ∀ a, OpenAt V 0 a ↔ OpenAt U 0 (left a)) (z : Real M) :
    ∃ a, Always V 0 (Walsh.half M) (join a z) (mask (join a z)) := by
  let P := fun n a => Pass V 0 (Walsh.half M) n (join a z) (mask (join a z))
  have t : IU821FO.ChoiceDef M P := fun i x =>
    passD _ _ _ i (x.join (RV.const z)) (maskD (x.join (RV.const z)))
  have s : Prefix.Desc P := fun _ _ l _ r => pass_mono l r
  obtain ⟨x,h⟩ := Prefix.compact t s (finite_survivor p e g z)
  refine ⟨x,fun n => ?_⟩
  obtain ⟨m,f⟩ := Vote.width V 0 (Walsh.half M) n
  obtain ⟨l,q,r⟩ := two_depths n m
  obtain ⟨y,v,u⟩ := h l
  have j := join_agree (back u) (show IU821FO.Agree z z l from fun _ _ => rfl)
  have b := ll r (leP l l)
  exact f _ _ _ _ (j.mono b) ((mask_agree j).mono b) (pass_mono q v)

theorem roll_list (M : Model.{u}) : childList M roll := by
  intro Γ A x i v w
  have y := leftD (moveD M v (w.join (RV.const (zeroTape M))))
  simp only [Masking.move,left_join] at y
  exact y

theorem roll_permutations (j : N M) : coordinatePair M (roll j) := by
  refine ⟨Masking.up j,Masking.down j,
    (inc_comp Computes.ident.left).pair (flip_comp (.kon j) Computes.ident.right),
    (dec_comp Computes.ident.left).pair (flip_comp (.kon j) Computes.ident.right),?_,?_,
    fun x i => roll_bit x j i⟩
  · intro i; rw [Masking.down,Masking.up,lo_cp,hi_cp,inc_dec,flip_twice,coords]
  intro i; rw [Masking.up,Masking.down,lo_cp,hi_cp,dec_inc,flip_twice,coords]

theorem join_shadow (p x : Real M) :
    mask (join x p) = join (shadow p x) p := by
  rw [Walsh.original]
  congr 1
  apply Real.by_bit
  intro i
  rw [Walsh.twist_bit,Walsh.phase,Walsh.slide_zero,shadow_bit,mask_digit]
  rfl

theorem pair_domain {V : Real M} {q : Real M}
    (t : Always V 0 h q (mask q)) :
    Prefix.Domain V 0 q ∧ Prefix.Domain V 0 (mask q) := by
  obtain ⟨P,l,r⟩ := not_not.mp (always_live t)
  exact ⟨(l _ _ r).1,(l _ _ r).2.1⟩
end IU881.Freeze.Block.Fourier
