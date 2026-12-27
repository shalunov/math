import SliceSemi
namespace IU872.ZF.To823
open IU823FO Classical
noncomputable section
universe u
variable {M : Model.{u}} {o f g : Fn M}
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000

open Computes
def EnumGraph (o : Fn M) (F : M.obj) :=
  Semi o (fun i => M.mem (M.ordered (lo i).v (hi i).v) F)

theorem enum_carrier (ho : Inside o) (A : M.obj) :
    ∃ C, ∀ F, M.mem F C ↔ M.mem F A ∧ EnumGraph o F := by
  apply sep
  have w (F : M.obj) : EnumGraph o F ↔
      ∃ t, Computes o (val M t) ∧ ∀ i : N M,
        M.mem (M.ordered (lo i).v (hi i).v) F ↔ ∃ j, val M t (cp i j) = 0 := by
    constructor
    · rintro ⟨g,h,e⟩
      obtain ⟨s,rfl⟩ := h.1.repr
      exact ⟨s,h,e⟩
    · rintro ⟨t,h,e⟩
      exact ⟨_,h,e⟩
  change D (IU823FO.base M) (fun F => EnumGraph o F)
  simp only [w]
  apply D.ex
  apply D.and (D.comp (FnV.fixed ho) (FnV.rd (V.last _)))
  fw

theorem EnumGraph.app {F : M.obj} (h : EnumGraph o F) (u : Computes o f)
    (v : Computes o g) :
    Semi o (fun i => M.mem (M.ordered (f i).v (g i).v) F) :=
  (Semi.pull h (u.pair v)).change (fun i => by simp only [lo_cp,hi_cp])

theorem enum_of_computes {F : M.obj} (a : Graph f F) (h : Computes o f) : EnumGraph o F := by
  apply (Semi.eq (ident.right (o:=o)) (h.ap ident.left)).change
  intro i
  constructor
  · intro e
    exact (a _).mpr ⟨_,congrArg (M.ordered _) (congrArg N.v e)⟩
  · intro p
    obtain ⟨j,eq⟩ := (a _).mp p
    obtain ⟨u,v⟩ := op_inj (M:=M) eq
    obtain rfl := N.ext u
    exact N.ext v

theorem computes_of_enum {F : M.obj} (a : Graph f F) (h : EnumGraph o F) :
    Computes o f := by
  obtain ⟨t,u,e⟩ := h
  let g := fun i => t (cp (cp (lo i) (lo (hi i))) (hi (hi i)))
  have d : Computes o g := u.ap ((ident.left.pair ident.right.left).pair ident.right.right)
  let s := fun i => firstZero (fun j => g (cp i j))
  have m (i) : g (cp i (s i)) = 0 ∧ ∀ j, j < s i → g (cp i j) ≠ 0 := by
    obtain ⟨j,hj⟩ := (e (cp i (f i))).mp (by
      simp only [lo_cp,hi_cp]
      exact (a _).mpr ⟨i,rfl⟩)
    exact firstZero_spec (d.ap ((kon i).pair ident)).1 (n:=cp (f i) j)
      (by simpa only [g,lo_cp,hi_cp] using hj)
  apply (d.search m).left.cong
  intro i
  have p := (e (cp i (lo (s i)))).mpr ⟨hi (s i),by simpa only [g,lo_cp,hi_cp] using (m i).1⟩
  simp only [lo_cp,hi_cp] at p
  obtain ⟨j,eq⟩ := (a _).mp p
  obtain ⟨u,v⟩ := op_inj (M:=M) eq
  obtain rfl := N.ext u
  exact N.ext v
end
end IU872.ZF.To823
