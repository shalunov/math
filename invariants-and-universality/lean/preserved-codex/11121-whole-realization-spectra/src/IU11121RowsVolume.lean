import IU11121RowsWordCounts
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

theorem mask_fin (mf : FiniteSet V m) (ms : Mask V.toSets m g) : FiniteSet V g := by
  obtain ⟨_,su,mg⟩ := ms
  exact (size_of_map mg (fin_sub mf su)).1

theorem whole_table (sp : Space V m F) (sub : V.sub A F) : Table V m A A := by
  intro w
  refine ⟨fun h => ⟨(sp _).mp (sub _ h),_,h,fun _ l => l⟩,?_⟩
  rintro ⟨mw,x,mx,s⟩
  have mx' := (sp _).mp (sub _ mx)
  have eq := V.map_ext mx' mw ((graph_sub mw mx' (fun _ l => l)).mp s)
  exact eq ▸ mx

theorem cylinder_volume (mf : FiniteSet V m) (sp : Space V m F)
    (ms : Mask V.toSets m g) (ce : ∀ w, V.mem w A ↔ V.mem w F ∧ V.sub g w) :
    number V A * internalExp 2 (number V g) = number V F := by
  obtain ⟨u,su,mg⟩ := ms
  have fu := fin_sub mf su
  have sa : V.sub A F := fun _ l => ((ce _).mp l).1
  have cy : Cylinder V.toSets F u g A := by
    intro w
    rw [ce]
    exact and_congr_right fun mw => graph_sub mg ((sp _).mp mw) su
  obtain ⟨w,diff⟩ := difference V.laws m u
  obtain ⟨d,extra⟩ := V.map_space w V.two
  obtain ⟨a,ua⟩ := V.map_space u V.two
  have mv : FiniteSubset V.toSets m m := ⟨fun _ l => l,mf⟩
  have ta := single_table sp su mg cy
  have l := refine_count sp sa su mv diff (raw_controls sp su cy) ta (whole_table sp sa) extra
  have r := refine_count sp (fun _ h => h) su mv diff (controls_space V F u)
    (full_table sp su ua) (whole_table sp (fun _ h => h)) extra
  rw [singleton_count,one_mul] at l
  rw [l,(size_of_map mg fu).2,← word_count fu ua,r,mul_comm]

def TicketSet (V : ZFCModel.{0}) (F b X : V.obj) :=
  ∀ z, V.mem z X → ∃ w j, V.mem w F ∧ V.mem j b ∧ z = V.ordered w j

def BelowMask (V : ZFCModel.{0}) (X g Y : V.obj) :=
  ∀ z, V.mem z Y ↔ V.mem z X ∧ ∃ w j, z = V.ordered w j ∧ V.sub g w

theorem below_exists (V : ZFCModel.{0}) (X g : V.obj) : ∃ Y, BelowMask V X g Y :=
  V.cut X (V.env g) (fun z => ∃ w j, z 0 = V.ordered w j ∧ V.sub (z 1) w) (by sets16410)

theorem ticket_fin (ff : FiniteSet V F) (bf : FiniteSet V b) (ts : TicketSet V F b X) :
    FiniteSet V X := by
  obtain ⟨p,hp⟩ := V.cartesian F b
  exact fin_sub (finite_prod ff bf hp) (fun _ l => (hp _).mpr (ts _ l))

theorem ticket_bound (ff : FiniteSet V F) (bf : FiniteSet V b) (ts : TicketSet V F b X) :
    number V X ≤ number V F * number V b := by
  obtain ⟨p,hp⟩ := V.cartesian F b
  rw [← prod_count ff bf hp]
  exact (number_le (ticket_fin ff bf ts) (finite_prod ff bf hp)).mp
    (sub_bound (fun _ l => (hp _).mpr (ts _ l)))

theorem ticket_volume (mf : FiniteSet V m) (sp : Space V m F) (bf : FiniteSet V b)
    (ts : TicketSet V F b X) (ms : Mask V.toSets m g) (read : BelowMask V X g Y) :
    number V Y * internalExp 2 (number V g) ≤ number V F * number V b := by
  obtain ⟨A,ha⟩ := V.cut F (V.env g) (fun z => V.sub (z 1) (z 0)) (by sets16410)
  have af := fin_sub (finite_space mf sp) (show V.sub A F from fun _ l => ((ha _).mp l).1)
  have ta : TicketSet V A b Y := by
    intro z mz
    obtain ⟨mx,w,j,rfl,s⟩ := (read _).mp mz
    obtain ⟨w',j',fw,jb,eq⟩ := ts _ mx
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
    exact ⟨_,_,(ha _).mpr ⟨fw,s⟩,jb,rfl⟩
  rw [← cylinder_volume mf sp ms (A:=A) ha,mul_right_comm (number V A)]
  exact mul_le_mul_of_nonneg_right (ticket_bound af bf ta) (ProductSpace.N.nonneg _)

end
end IU11121.Spectra.FreshRows
