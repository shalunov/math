import IU311BlockCount
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000


variable {g P K F n a b I ar L e : M.obj}

def CodeRow (M : Model.{u}) (g F : M.obj) (k : N M) (s : M.obj) :=
  s ≠ M.empty ∧ ∀ z, M.mem z s → ∃ j : N M, point M g F k j = z

def SliceLabel (M : Model.{u}) (I ar L e n a b g F i w : M.obj) :=
  ∃ A, Block M I ar L e n a b A w ∧ CodeRow M g F (asN M i) A

theorem slice_def (I ar L e n a b g F : M.obj) :
    D (base M).up (fun t => SliceLabel M I ar L e n a b g F t.1 t.2) := by
  unfold SliceLabel CodeRow point token
  repeat' first | with_reducible apply cellBlockD | step311

theorem has_point {s : M.obj} (ne : s ≠ M.empty) : ∃ z, M.mem z s := by
  apply Classical.byContradiction
  intro no
  exact ne (M.ext _ _ fun z => ⟨fun h => (no ⟨_,h⟩).elim,fun h => (M.empty_spec z h).elim⟩)

theorem slices_separate (bg : Bank M g) (hf : Win M F) {i j w : M.obj}
    (hi : M.mem i M.omega) (hj : M.mem j M.omega)
    (a₁ : SliceLabel M I ar L e n a b g F i w) (a₂ : SliceLabel M I ar L e n a b g F j w) :
    i = j := by
  obtain ⟨A,hA,ne,x⟩ := a₁
  obtain ⟨B,hB,_,y⟩ := a₂
  obtain rfl := support_unique hA.1 hB.1
  obtain ⟨z,hz⟩ := has_point ne
  obtain ⟨u,hu⟩ := x _ hz
  obtain ⟨v,hv⟩ := y _ hz
  have eq := (bg.unique hf hf (hu.trans hv.symm)).2.1
  exact congrArg N.v ((asN_v (⟨i,hi⟩ : N M)).symm.trans (eq.trans (asN_v ⟨j,hj⟩)))

theorem point_pool {k j : N M} (P : M.obj) (hf : Win M F) :
    InPool M P (point M (rawBank M P) F k j) :=
  ⟨j,_,enc_real _ _,((rawBank_spec P).2 _ hf k j).symm⟩

theorem array_values {d x z : M.obj} (hx : ArrayOn M d x) :
    M.mem z (Values M x) ↔ ∃ i, M.mem i d ∧ read M x i = z := by
  constructor
  · intro hm
    obtain ⟨_,i,hi⟩ := (mem_values _ _).mp hm
    obtain ⟨j,hj,eq⟩ := (hx.1 _).mp hi
    exact ⟨j,hj,(op_inj eq).2.symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact values_array hx _ hi

/-- The same internal symbol (F,k) can replace every coordinate in any
given finite cylinder. Distinctness is obtained by finite packing. -/
theorem replace_array {d x : M.obj} (sm : Small M d) (ne : d ≠ M.empty)
    (hx : ArrayOn M d x) (l : N M) (bg : Bank M g) (hf : Win M F) (k : N M) :
    ∃ y, ArrayOn M d y ∧ Injects M d y ∧ cylinder M d l x y ∧
      CodeRow M g F k (Values M y) := by
  let subset (i : M.obj) := cut M (Cantor M) (fun z =>
    Near M l (read M x i) z ∧ ∃ j, point M g F k j = z)
  obtain ⟨D,_,he⟩ := map_exists d (f:=subset) (by unfold subset Near point token; obj311)
  have spec (i) (hi : M.mem i d) (z) : M.mem z (read M D i) ↔ M.mem z (Cantor M) ∧
      Near M l (read M x i) z ∧ ∃ j, point M g F k j = z := by
    rw [he _ hi]
    unfold subset Near point token
    exact mem_cut _ (by obj311) _
  obtain ⟨y,hy,inj,fit⟩ := finite_packing (domains:=D) sm (small_empty M) (by
    intro i hi s hs
    obtain ⟨j,hj,no⟩ := bg.fresh hf k (hx.2 i hi) l hs
    exact ⟨_,(spec _ hi _).mpr ⟨bg.real _ hf k j,hj,j,rfl⟩,no⟩)
  have hit (i) (hi : M.mem i d) := (spec _ hi _).mp (fit i hi).1
  have arr : ArrayOn M d y := ⟨hy,fun i hi => (hit i hi).1⟩
  refine ⟨y,arr,inj,fun i hi => (hit _ hi).2.1,?_,?_⟩
  · obtain ⟨i,hi⟩ := has_point ne
    exact fun eq => M.empty_spec _ (eq ▸ values_array arr i hi)
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := (array_values arr).mp hz
    exact (hit i hi).2.2

theorem make_slice {A w : M.obj} {n : N M} (ad : AD M)
    (raw : Raw M P K) (bank : UniformCells M I ar L e P)
    (ha : OrdSeq M I n a) (hb : M.sub b n.v)
    (hA : Win M A) (ne : A ≠ M.empty) (inside : ∀ z, M.mem z A → InPool M P z)
    (block : Block M I ar L e n.v a b A w)
    (hf : Win M F) (k : N M) :
    ∃ w', SliceLabel M I ar L e n.v a b (rawBank M P) F k.v w' := by
  obtain ⟨m,x,hx⟩ := finite_roster hA.1
  have arr : ArrayOn M m.v x := ⟨hx.on,fun i hi => hA.2 _ ((hx.range _).mpr ⟨_,hi,rfl⟩)⟩
  have eq : Values M x = A := M.ext _ _ fun r => (array_values arr).trans (hx.range r).symm
  have source : Active M I ar L e n.v a b x := ⟨w,by rwa [eq]⟩
  have good := bank m n a b ha hb x arr hx.inj
    (fun i hi => inside _ ((hx.range _).mpr ⟨_,hi,rfl⟩))
  have cat := marked_category_of_AD ad (empty_mark M m.v)
    (numeralNumber_spec m).1 (numeralNumber_spec m).2
  obtain ⟨l,hl⟩ := stable_patch cat arr good source
  obtain ⟨z,hz⟩ := has_point ne
  obtain ⟨i,hi,_⟩ := (hx.range _).mp hz
  have mn : m.v ≠ M.empty := fun e => M.empty_spec _ (e ▸ hi)
  obtain ⟨y,hy,iy,cy,code⟩ := replace_array (small_nat m) mn arr l (rawSupply raw).1 hf k
  have pool (j) (hj : M.mem j m.v) : InPool M P (read M y j) := by
    obtain ⟨v,ev⟩ := code.2 _ (values_array hy j hj)
    rw [← ev]
    exact point_pool P hf
  obtain ⟨v,hv⟩ := hl y hy (bank _ _ _ _ ha hb _ hy iy pool) cy
  exact ⟨v,_,hv,by rw [asN_v]; exact code⟩

end IU311Internal
