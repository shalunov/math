import IU881Valuation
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

def tiles (m : Nat) (k : N M) (J : N M → M.obj) :=
  cut M (IU882.C M) fun x => ∃ i, grid m k i ∧ M.mem x (J i)

theorem tiles_spec (d : ObjBank objs) (m : Nat) (k : N M) (x : M.obj) :
    M.mem x (tiles m k objs) ↔ M.mem x (IU882.C M) ∧ ∃ i, grid m k i ∧ M.mem x (objs i) := by
  apply mem_cut; apply D.exN
  let j := Num.norm (V.last (base M))
  exact (gridD m (Num.const _) j).and ((V.root M).up.mem (d j))

theorem ObjBank.pre (d : ObjBank objs) (a : N M) : ObjBank (fun i => objs (cp a i)) :=
  fun _ _ _ u => d ((Num.const _).cp u)

theorem tiledBank (d : ObjBank objs) (m : Nat) (k : N M) :
    ObjBank (fun i => tiles m k (fun j => objs (cp i j))) := by
  intro Γ A i p
  apply vcut (V.const _); apply D.exN
  let j := Num.norm (V.last A.up)
  exact (gridD m (Num.const _) j).and ((V.last A).up.mem (d (p.up.up.cp j)))

theorem tiles_split (d : ObjBank objs) (m : Nat) (k : N M) :
    tiles (m+1) k objs = rangeSet (pow k) (fun i => tiles m k (fun j => objs (cp i j))) := by
  apply M.ext; intro x
  rw [tiles_spec d,range_spec (tiledBank d m k)]
  apply and_congr_right; intro t
  constructor
  · rintro ⟨i,h,e⟩
    exact ⟨_,h.2.1,(tiles_spec (d.pre _) _ _ x).mpr ⟨t,_,h.2.2,by rwa [← h.1]⟩⟩
  rintro ⟨i,h,e⟩
  obtain ⟨_,j,v,w⟩ := (tiles_spec (d.pre i) m k x).mp e
  exact ⟨_,grid_cp.mpr ⟨h,v⟩,w⟩

theorem grid_valuation (l : BoundedAdd M meas) (d : ObjBank objs)
    (p : ∀ i, grid m k i → M.mem (objs i) (ActualBorel M))
    (q : ∀ i j, grid m k i → grid m k j → ∀ x, M.mem x (objs i) → M.mem x (objs j) → i=j) :
    M.mem (tiles m k objs) (ActualBorel M) ∧
    gsum m k (fun i => inc (cutVal M (meas (objs i)))) = inc (cutVal M (meas (tiles m k objs))) := by
  induction m generalizing objs with
  | zero =>
    have z := p 0 rfl
    have t : M.sub (objs 0) (IU882.C M) := (M.power_spec _ _).mp ((actualBorel_sigma M).1 _ z)
    have e : tiles 0 k objs = objs 0 := by
      apply M.ext; intro x; rw [tiles_spec d]
      constructor
      · rintro ⟨_,i,h,u⟩; rwa [show i=0 from h] at u
      intro h; exact ⟨t _ h,0,rfl,h⟩
    rw [e]; exact ⟨z,rfl⟩
  | succ m ih =>
    let L := fun i => tiles m k (fun j => objs (cp i j))
    have e (i : N M) (w : i < pow k) := ih (d.pre i) (fun j h => p _ (grid_cp.mpr ⟨w,h⟩))
      (fun j b h t x v u => (cp_inj (q _ _ (grid_cp.mpr ⟨w,h⟩) (grid_cp.mpr ⟨w,t⟩) x v u)).2)
    have z : ObjBank L := tiledBank d m k
    have t (i j : N M) (h : i < j) (g : j < pow k) (x : M.obj) : ¬ (M.mem x (L i) ∧ M.mem x (L j)) := by
      rintro ⟨s,b⟩
      obtain ⟨_,a,w,u⟩ := (tiles_spec (d.pre i) _ _ _).mp s
      obtain ⟨_,c,y,v⟩ := (tiles_spec (d.pre j) _ _ _).mp b
      exact ne_of_lt h (cp_inj (q _ _ (grid_cp.mpr ⟨trans h g,w⟩) (grid_cp.mpr ⟨g,y⟩) _ u v)).1
    obtain ⟨b,y⟩ := bank_result l z (pow k) (fun i h => (e i h).1) t
    rw [tiles_split d]
    refine ⟨b,Eq.trans ?_ y⟩
    have r : Coded (fun i => inc (cutVal M (meas (objs i)))) :=
      fun _ _ _ h => (cutValV (l.law.code (d h))).inc
    exact sum_congr (r.fibers m k) (fun _ _ _ h => (cutValV (l.law.code (z h))).inc)
      (fun i v => (e i v).2)

def prefixTiles (l : N M) (m : Nat) (k a i : N M) := inputCell M (gridWord l m k a i)
theorem prefix_bank (l : N M) (m : Nat) (k a : N M) : ObjBank (prefixTiles l m k a) :=
  fun _ _ _ v => inputCellV (gridWordV _ _ (Num.const _) (Num.const _) v)

theorem prefix_spec (h : Level l a) (g : grid m k b) (x : Real M) :
    InCyl x (gridWord l m k a b) ↔ (Cyl x l = a ∧ rows l m k x = b) := by
  obtain ⟨z,rfl,rfl⟩ := rows_onto l h g
  rw [canonical_word (gridWord_level ⟨z,rfl⟩ g),gridWord_rows,eq_comm,rows_prefix]

theorem prefix_tiles (h : Level l a) (m : Nat) (k : N M) :
    tiles m k (prefixTiles l m k a) = inputCell M a := by
  apply M.ext; intro x
  rw [tiles_spec (prefix_bank _ _ _ _),inputCell_spec,canonical_word h]
  apply and_congr_right; intro t
  constructor
  · rintro ⟨b,g,w⟩
    exact ((prefix_spec h g _).mp ((inputCell_spec _ _).mp w).2).1.symm
  intro e
  have g := rows_mem l m k (view M x)
  exact ⟨_,g,(inputCell_spec _ _).mpr ⟨t,(prefix_spec h g _).mpr ⟨e.symm,rfl⟩⟩⟩

theorem prefix_integral (v : BoundedAdd M meas) (h : Level l a) (m : Nat) (k : N M) :
    totalMass m k (fun i => cutVal M (meas (prefixTiles l m k a i))) = cutVal M (meas (inputCell M a)) := by
  have z := grid_valuation (m:=m) (k:=k) v (prefix_bank l m k a)
    (fun i _ => native_borel_cylinder _ _)
    (fun i j p q x e g =>
      ((prefix_spec h p _).mp ((inputCell_spec _ x).mp e).2).2.symm.trans
        ((prefix_spec h q _).mp ((inputCell_spec _ x).mp g).2).2)
  rw [prefix_tiles h] at z
  exact congrArg FC.re z.2
end IU881.Freeze.Block.Fourier
