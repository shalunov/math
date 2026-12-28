import IU11121RowsCapacity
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


variable {w₀ e₀ ρ₀ : V.obj}

theorem allocation_step (law : Law V i b μ w₀ e₀ ρ₀) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (gr : Graph V.toSets i b y p d μ f ν)
    (avail : Available V i b μ y c d f ν) (ma : V.mem a d)
    (sep : Apart V D a) (prior : Allocated V i b μ y c d f ν D) :
    Allocated V i b μ y c d f ν (V.adjoin D a) := by
  intro r mr
  have pr := law.1.2.1
  have al := sigma_field pr.1
  obtain ⟨u,g,mu,pg,yes,no⟩ := avail _ ma
  have m1 := inM al mr mu
  have m2 := inO al mr mu
  obtain ⟨s,h,old⟩ := prior _ m1
  obtain ⟨v,mv,reg⟩ := restricted_event pr sy prod gr m1 ma
  obtain ⟨t,mt,bound,eq⟩ := slice_value law (inO al m1 old.1) _
    (enough_space pr sy prod gr m1 old sep mv reg)
  have sub : V.sub t (meetE V r u) := fun _ m => ((onO _ _ _ _).mp (bound _ m)).1
  have tu : V.sub t u := fun _ m => ((onM _ _ _ _).mp (sub _ m)).2
  have ds : Disjoint V.toSets s t := fun _ l m => ((onO _ _ _ _).mp (bound _ m)).2 l
  have pgt : Part V i b μ y c f g t :=
    ⟨pg.1,fun _ m l => pg.2 _ m (join_sub l tu)⟩
  obtain ⟨s₁,h₁,one⟩ := attach_cell pr gr.1 old sep mv reg mt sub ds pgt
    (fun _ m => yes _ (tu _ m)) eq
  obtain ⟨s',h',old'⟩ := prior _ m2
  obtain ⟨v',mv',reg'⟩ := restricted_event pr sy prod gr m2 ma
  have zero : V.app ν v' = V.empty := by
    apply no _ mv' (fun _ m => ((reg' _).mp m).2)
    intro x z hit
    exact ((onO _ _ _ _).mp (row_at.mp ((reg' _).mp hit).1)).2
  have em := sigma_empty pr.1
  have empty : Part V i b μ y c f g V.empty :=
    ⟨pg.1,fun _ _ sv _ => by rw [empty_bound (V := V) sv,pr.2.2.2.1]⟩
  obtain ⟨s₂,h₂,two⟩ := attach_cell pr gr.1 old' sep mv' reg' em
    (fun _ m => (V.laws.empty_spec _ m).elim) (fun _ _ => V.laws.empty_spec _) empty
    (fun _ m => (V.laws.empty_spec _ m).elim)
    (((qty_zero (probability_charge pr).1 em).mpr pr.2.2.2.1).trans
      ((qty_zero (probability_charge gr.1).1 mv').mpr zero).symm)
  have dis : Disjoint V.toSets (meetE V r u) (omitE V r u) :=
    fun _ m k => ((onO _ _ _ _).mp k).2 ((onM _ _ _ _).mp m).2
  have whole := combine_regions pr gr.1 dis one two
  have same : joinE V (meetE V r u) (omitE V r u) = r := by
    apply V.laws.ext
    intro x
    rw [onJ,onM,onO]
    tauto
  rw [same] at whole
  exact whole

theorem allocate_cells (law : Law V i b μ w₀ e₀ ρ₀) (sy : Sigma V.toSets y c)
    (prod : Product V.toSets i b y c p d) (mf : V.Map f i y)
    (gr : Graph V.toSets i b y p d μ f ν) (avail : Available V i b μ y c d f ν)
    (cells : CellFamily V d D) (fin : FiniteSet V D) : Allocated V i b μ y c d f ν D := by
  have pr := law.1.2.1
  obtain ⟨T,hT⟩ := V.cut (V.power D)
    (push i (push b (push μ (push y (push c (push d (push f (push ν (V.env V.empty)))))))))
    _ (dAllocation V 1 2 3 4 5 6 7 8 0 9)
  have read (A) : V.mem A T ↔ V.sub A D ∧ Allocated V i b μ y c d f ν A :=
    (hT _).trans (and_congr (V.laws.power_spec _ _) (allocation_iff pr gr.1 mf))
  suffices m : V.mem D T from ((read D).mp m).2
  refine finite_induction T ((read _).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,
    allocated_empty pr prod mf gr⟩) ?_ ⟨fun _ m => m,fin⟩
  intro A a small ma off m
  refine (read _).mpr ⟨fun x h => ((V.adjoin_iff _ _ _).mp h).elim (small.1 x)
    (fun eq => eq.symm ▸ ma),allocation_step law sy prod gr avail (cells.1 _ ma)
      ?_ ((read _).mp m).2⟩
  rintro z ⟨j,mj,hj⟩
  exact cells.2 j a (small.1 _ mj) ma (fun e => off (e ▸ mj)) z hj

end
end IU11121.Spectra.FreshRows
