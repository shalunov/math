import IU881GridValuation
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block.Fourier
open IU862.Native.Arithmetic hiding add_assoc mul_add mul_zero mul_comm mul_assoc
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
open IU821FO (pow pow_pos stretch stretchD stretch_zero stretch_s)
local infixl:70 " *ₘ " => IU862.Native.Arithmetic.times
local infixl:65 " +ₘ " => plus
open IU821FO (Level extend InCyl Cyl cyl_eq own)
variable {β r s : Nat} {u v : N M}
open IU821FO (cylD)
open IU821FO (agreeCyl unword unword_cyl)
variable {objs : N M → M.obj} {meas : M.obj → M.obj}

theorem raw_add (h : NativeFair M μ) : BoundedAdd M (IU823FO.read M μ) := by
  have l := prob_finite_cut h.1
  exact ⟨⟨fun v => (V.const _).rd v,fun e => l.1.2 _ e,l.2.1,
    fun e g d => law_add l e g d⟩,fun e => l.2.2.1 _ e⟩

def cylinderValue (M : Model.{u}) (μ : M.obj) (n : N M) :=
  cutVal M (IU823FO.read M μ (TapeCylinder M n (zeroTape M)))

theorem tile_value (h : NativeFair M μ) (e : Level l a) (g : grid m k b) :
    cutVal M (IU823FO.read M μ (prefixTiles l m k a b)) = cylinderValue M μ (start l m k) := by
  obtain ⟨y,r⟩ := gridWord_level e g
  rw [prefixTiles,r,inputCell_eq,cylinderValue,orbit_fair_cylinders h _ y (zeroTape M)]

theorem value_scale (h : NativeFair M μ) (e : Level l a) (m : Nat) (k : N M) :
    cylinderValue M μ (start l m k) * volume m k =
      cutVal M (IU823FO.read M μ (inputCell M a)) := by
  have c : RC (fun i => cutVal M (IU823FO.read M μ (prefixTiles l m k a i))) :=
    fun _ _ _ u => cutValV ((V.const μ).rd (prefix_bank l m k a u))
  rw [← total_const]
  exact (total_congr (RC.const _) c (fun i v => (tile_value h e v).symm)).trans
    (prefix_integral (raw_add h) e m k)

theorem value_density (h : NativeFair M μ) (n : N M) :
    cylinderValue M μ n = density n := by
  have t : inputCell M (emptyWord M) = IU882.C M := by
    apply M.ext; intro i
    rw [emptyWord,inputCell_eq,tapeCylinder_spec]
    exact ⟨And.left,fun e => ⟨e,fun j l => (lt0 _ l).elim⟩⟩
  have g : Level 0 (emptyWord M) := ⟨_,rfl⟩
  have e := value_scale h g 1 n
  have z : width M 1 = 1 := rfl
  rw [start,lineSlot,z,IU862.Native.Arithmetic.one_mul,zp,volume,volume,t,h.1.2.2.1,cv_one] at e
  have d := density_inverse n
  calc
    _ = cylinderValue M μ n * (period n * density n) := by rw [d]; grind only
    _ = (cylinderValue M μ n * (period n * 1)) * density n := by grind only
    _ = _ := by rw [e]; grind only

theorem prefix_density (h : NativeFair M μ) (e : Level l a) :
    cutVal M (IU823FO.read M μ (inputCell M a)) = density l := by
  obtain ⟨x,rfl⟩ := e
  rw [inputCell_eq,orbit_fair_cylinders h l x (zeroTape M)]
  exact value_density h l

theorem tile_scale (h : NativeFair M μ) (e : Level l a) (m : Nat) (k : N M) :
    cylinderValue M μ (start l m k) = density l * normalizer m k := by
  have b := value_scale h e m k
  rw [prefix_density h e] at b
  rw [← b,mul_assoc,norm_inverse]; grind only

def integ (M : Model.{u}) (μ : M.obj) (P : Real M → M.obj) (X : M.obj) :=
  cutVal M (railIntegral P μ X)

theorem fixed_integral (p : UnitRail M P) (h : NativeFair M μ) (e : M.mem X (ActualBorel M))
    (q : inUnit M Y) (t : ∀ x : Real M, M.mem x.v X → P x = Y) :
    integ M μ P X = cutVal M Y * cutVal M (IU823FO.read M μ X) := by
  have v := rail_between p (prob_finite_cut h.1) e q.1 q.1 (fun x a => by rw [t x a]; exact ⟨subId _,subId _⟩)
  rw [integ,eqSub v.2 v.1,cv_mul q ((raw_add h).unit e)]

theorem prefix_average {J : N M → SR M} (p : UnitRail M P) (h : NativeFair M μ)
    (e : Level l a) (g : RC J)
    (t : ∀ x : Real M, Cyl x l = a → cutVal M (P x) = J (rows l m k x)) :
    integ M μ P (inputCell M a) = density l * avg m k J := by
  let L := fun i => integ M μ P (prefixTiles l m k a i)
  have s := integral_add p h
  have d : RC L := fun _ _ _ u => cutValV (s.law.code (prefix_bank l m k a u))
  have b (x : Real M) : inUnit M (P x) := ⟨p.r.cut _,p.b _⟩
  have q (i : N M) (v : grid m k i) : L i = (density l * normalizer m k) * J i := by
    obtain ⟨y,r,z⟩ := rows_onto l e v
    have u : cutVal M (P y) = J i := by rw [t y r,z]
    have w (x : Real M) (f : M.mem x.v (prefixTiles l m k a i)) : P x = P y := by
      obtain ⟨α,γ⟩ := (prefix_spec e v x).mp (by
        have b := ((inputCell_spec _ _).mp f).2
        rwa [view_eq] at b)
      have d : cutVal M (P x) = cutVal M (P y) := by rw [u,t x α,γ]
      exact (cv_raw (b x)).symm.trans ((congrArg (fun x => x.pos.v) d).trans (cv_raw (b y)))
    unfold L
    rw [fixed_integral (X:=prefixTiles l m k a i) p h (native_borel_cylinder _ _) (b y) w,u,tile_value h e v,tile_scale h e]
    exact mul_comm _ _
  have u := total_congr d ((RC.const _).mul g) q
  rw [total_scale _ g] at u
  change cutVal M (railIntegral P μ (inputCell M a)) = _
  rw [← prefix_integral s e m k]
  exact u.trans (mul_assoc _ _ _)
end IU881.Freeze.Block.Fourier
