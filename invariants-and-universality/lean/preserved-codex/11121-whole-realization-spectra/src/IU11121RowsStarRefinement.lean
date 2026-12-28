import IU11121RowsStarBudget
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}

theorem ticket_sub (ts : TicketSet V P b X) (pf : V.sub P F) : TicketSet V F b X := by
  intro z mz
  obtain ⟨w,j,mw,mj,e⟩ := ts _ mz
  exact ⟨_,_,pf _ mw,mj,e⟩

theorem ticket_witness (ts : TicketSet V P b X) (fp : FiniteSet V P)
    (fb : FiniteSet V b) (pos : 0 < weightBelow V X s) :
    ∃ w j, V.mem w P ∧ V.sub s w ∧ V.atPair X w j := by
  obtain ⟨Y,rd⟩ := below_exists V X s
  have fy := fin_sub (ticket_fin fp fb ts) (show V.sub Y X from fun _ l => ((rd _).mp l).1)
  have yp : 0 < number V Y := by
    by_contra! no
    rw [weight_read rd,le_antisymm no (ProductSpace.N.nonneg _),zero_mul] at pos
    exact lt_irrefl _ pos
  obtain ⟨z,mz⟩ := (number_pos fy).mp yp
  obtain ⟨w,j,mw,_,rfl⟩ := ts _ ((rd _).mp mz).1
  obtain ⟨mx,sw⟩ := (below_pair rd).mp mz
  exact ⟨w,j,mw,sw,mx⟩

theorem star_refinement (sc : Scale V.toSets Φ N) {k n : Iℕ V}
    (cr : Creature V.toSets .star Φ N k.val (n+1).val g P)
    (test : Check V.toSets .star N k.val g h)
    (sp : Space V (V.app N k.val) F) (bf : FiniteSet V b) (bp : 0 < number V b)
    (ts : TicketSet V P b X) (large : number V F * number V b ≤ maskFactor k * weightBelow V X h) :
    ∃ s Q, Creature V.toSets .star Φ N k.val n.val s Q ∧ V.sub h s ∧ V.sub g s ∧ V.sub Q P ∧
      (∀ w, V.mem w Q ↔ V.mem w P ∧ V.sub s w ∧ ∃ j, V.atPair X w j) ∧
      weightBelow V X h ≤ weightBelow V X s ∧
      ∀ r, Check V.toSets .star N k.val s r →
        maskFactor k * weightBelow V X s ≤ maskFactor k * weightBelow V X r + weightBelow V X s ∧
        maskFactor k * weightBelow V X r ≤ maskFactor k * weightBelow V X s + weightBelow V X s := by
  have fm := (show Iℕ V from ⟨_,(sc.2.1.2 _ k.num).1⟩).finite
  have pf : V.sub P F := fun _ l => (sp _).mpr (cr.2.2.2.2.1 _ l).1
  obtain ⟨s,ms,hs,budget,gain,stable⟩ :=
    stable_mask fm sp bf bp (ticket_sub ts pf) test.1 k large
  have pos : 0 < weightBelow V X s := by
    by_contra! no
    rw [le_antisymm (gain.trans no) (ProductSpace.N.nonneg _),mul_zero] at large
    exact (times_pos (space_pos fm sp) bp).not_ge large
  obtain ⟨w,j,mw,sw,xw⟩ := ticket_witness ts (fin_sub (finite_space fm sp) pf) bf pos
  obtain ⟨Q,rd⟩ := V.cut P (push s (V.env X))
    (fun z => V.sub (z 1) (z 0) ∧ ∃ j, V.atPair (z 2) (z 0) j) (by sets16410)
  refine ⟨s,Q,?_,hs,join_sub (V:=V) test.2.1 hs,fun _ l => ((rd _).mp l).1,rd,gain,?_⟩
  · have nk : n ≤ k := (plus_incr n ProductSpace.N.one_pos).le.trans
      (show n+1 ≤ k from cr.2.1)
    refine ⟨n.num,nk,ms,nonempty_set ((rd _).mpr ⟨mw,sw,j,xw⟩),?_,by simp,
      fun _ => star_budget sc cr test ms budget⟩
    intro v mv
    obtain ⟨vp,sv,_⟩ := (rd _).mp mv
    exact ⟨(cr.2.2.2.2.1 _ vp).1,sv⟩
  intro r check
  obtain ⟨mr,sr,le⟩ := (star_check sc k).mp check
  exact stable _ mr sr le

end
end IU11121.Spectra.FreshRows
