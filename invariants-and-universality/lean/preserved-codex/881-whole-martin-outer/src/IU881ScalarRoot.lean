import IU881FiniteScalar
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add
open IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

def lowerRoot (M : Model.{u}) (X : M.obj) :=
  M.sUnion (cut M (NumberCuts M) (fun t => M.sub (CutMul M t t) X))

theorem lowerRootV (v : V A f) : V A (fun t => lowerRoot M (f t)) := by
  have r : V A (fun t => cut M (NumberCuts M) (fun s => M.sub (CutMul M s s) (f t))) :=
    vcut (V.const _) (dsub (vCutOp true (V.last A) (V.last A)) v.up)
  exact r.su

theorem lowerRoot_mem (X y : M.obj) : M.mem y (lowerRoot M X) ↔
    ∃ t, M.mem t (NumberCuts M) ∧ M.sub (CutMul M t t) X ∧ M.mem y t := by
  rw [lowerRoot,M.union_spec]
  exact exists_congr fun t => by
    rw [mem_cut _ (dsub (vCutOp true (V.root M) (V.root M)) (V.const X)),and_assoc]

theorem lowerRoot_cut (X : M.obj) : M.mem (lowerRoot M X) (NumberCuts M) := by
  apply (numerical_cut_spec _).mpr
  refine ⟨?_,?_,?_⟩
  · intro x h
    obtain ⟨t,c,_,u⟩ := (lowerRoot_mem _ _).mp h
    exact ((numerical_cut_spec _).mp c).1 _ u
  · intro x y a b h
    obtain ⟨t,c,l,u⟩ := (lowerRoot_mem _ _).mp b
    exact (lowerRoot_mem _ _).mpr ⟨t,c,l,((numerical_cut_spec _).mp c).2.1 _ _ a u h⟩
  intro x h
  obtain ⟨t,c,l,u⟩ := (lowerRoot_mem _ _).mp h
  obtain ⟨y,v,z⟩ := ((numerical_cut_spec _).mp c).2.2 _ u
  exact ⟨y,(lowerRoot_mem _ _).mpr ⟨t,c,l,v⟩,z⟩

theorem fit_bound (s : NN M) (t : M.obj) (c : M.mem t (NumberCuts M))
    (u : M.sub (CutMul M t t) s.v) : M.sub t (s + 1).v := by
  rcases cut_comparable (cutOne_mem M) c with h|h
  · have e := cut_left_scale_mono c (cutOne_mem M) c h
    rw [cut_mul_one c] at e
    exact subChain e (subChain u (cut_add_increasing s.ok (cutOne_mem M)))
  have e := cut_add_increasing (cutOne_mem M) s.ok
  rw [cutAdd_comm (cutOne_mem M) s.ok] at e
  exact subChain h e

def root (s : NN M) : NN M := ⟨_,lowerRoot_cut s.v,by
  obtain ⟨q,u⟩ := (s+1).bound
  refine ⟨q,fun y v => ?_⟩
  obtain ⟨t,c,l,h⟩ := (lowerRoot_mem _ _).mp v
  exact u _ (fit_bound s t c l _ h)⟩

theorem root_lower (s : NN M) : root s * root s ≤ s := by
  have c := (root s).ok
  intro y h
  have e := qCode_read (((numerical_cut_spec _).mp (cutMul_mem c c)).1 _ h)
  rw [← e] at h ⊢
  obtain ⟨p,q,a,b,l⟩ := (cutMul_has c c _).mp h
  obtain ⟨t,f,g,u⟩ := (lowerRoot_mem _ _).mp a
  obtain ⟨r,i,j,v⟩ := (lowerRoot_mem _ _).mp b
  rcases cut_comparable f i with h|h
  · exact j _ ((cutMul_has i i _).mpr ⟨p,q,h _ u,v,l⟩)
  exact g _ ((cutMul_has f f _).mpr ⟨p,q,u,h _ v,l⟩)

theorem root_upper (s t : NN M) (h : t*t ≤ s) : t ≤ root s :=
  fun _ u => (lowerRoot_mem _ _).mpr ⟨_,t.ok,h,u⟩

theorem root_exact (s : NN M) : root s * root s = s := by
  apply le_antisymm (root_lower _)
  by_contra h
  obtain ⟨q,v⟩ := nn_gap (lt_of_not_ge h)
  let t := root s
  obtain ⟨r,u⟩ := (t+t+1).bound
  let a := rat (qDiv q r)
  let b := min 1 a
  have h₁ : b ≤ 1 := min_le_left _ _
  have h₂ : b ≤ a := min_le_right _ _
  have h₃ : 0 < b := lt_min (rat_pos (qOne M)) (rat_pos _)
  have g : a * rat r = rat q := NN.ext ((cut_mul_rational _ _).trans
    (rationalCut_congr (q_mul_div_cancel _ _)))
  have e : b * (t+t+b) ≤ rat q := calc
    _ ≤ b * (t+t+1) := by apply nn_scale; rw [add_comm _ b,add_comm _ (1 : NN M)]; exact nn_mono h₁ _
    _ ≤ b * rat r := nn_scale u _
    _ ≤ a * rat r := by rw [mul_comm b,mul_comm a]; exact nn_scale h₂ _
    _ = _ := g
  have z : (t+b)*(t+b) ≤ s := calc
    _ = b * (t+t+b) + t*t := by grind
    _ ≤ rat q + t*t := nn_mono e _
    _ ≤ s := by rw [add_comm]; exact v
  have w := root_upper _ _ z
  change t+b ≤ t at w
  exact (not_le.mpr h₃) (nn_cancel (r:=t) (by rw [add_comm,zero_add]; exact w))
end IU881.Freeze.Block.Fourier
