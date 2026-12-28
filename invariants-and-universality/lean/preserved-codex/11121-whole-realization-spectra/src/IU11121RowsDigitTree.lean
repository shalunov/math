import IU11121RowsDenseTable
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
variable {π τ σ : V.obj}
variable {R : V.obj} {side : Bool}

theorem bit_bound (std : StandardApp V) (bk : DigitBook V N d C)
    (db : BitDomain V d V.omega J) (fin : FiniteSubset V.toSets U J) :
    ∃ e B, V.mem e V.omega ∧ BitDomain V d e B ∧ V.sub U B := by
  obtain ⟨R,rr⟩ := V.relate U V.omega (V.env U)
    (fun z => ∃ j, z 0 = V.ordered (z 1) j) (by sets16410)
  obtain ⟨h,mh,ev⟩ := select rr (by
    intro z mz
    obtain ⟨i,j,mi,_,eq⟩ := (db _).mp (fin.1 _ mz)
    exact ⟨i,mi,j,eq⟩)
  obtain ⟨e,bound⟩ := numeric_image_bound fin.2 mh
  obtain ⟨B,de⟩ := bit_domain std bk.1 (V.omega_ord.1 _ e.num)
  refine ⟨_,B,e.num,de,?_⟩
  intro z mz
  obtain ⟨i,j,_,mj,eq⟩ := (db _).mp (fin.1 _ mz)
  obtain ⟨j',eq'⟩ := ev z mz
  have e' : V.app h z = i := (ordered_inj (M:=V) (eq'.symm.trans eq)).1
  exact (de _).mpr ⟨i,j,e' ▸ bound _ mz,mj,eq⟩

theorem restrict_digits (dx : DigitWord V N a x) (sub : V.sub i a) :
    ∃ v, DigitWord V N i v ∧ V.sub v x := by
  obtain ⟨v,mv,ev⟩ := restrict_map dx.1 sub
  refine ⟨v,⟨mv,?_⟩,?_⟩
  · intro j mj
    rw [ev _ mj]
    exact dx.2 _ (sub _ mj)
  intro z mz
  obtain ⟨j,mj,rfl⟩ := mv.1 _ mz
  rw [ev _ mj]
  exact (dx.1.2 _ (sub _ mj)).2

def CodedTree (V : ZFCModel.{0}) (N d C S T : V.obj) :=
  ∀ v, V.mem v T ↔ (∃ i, V.mem i V.omega ∧ DigitWord V N i v) ∧
    ∃ w x, V.mem w S ∧ DigitWord V N V.omega x ∧ CodesDigits V d C V.omega x w ∧ V.sub v x

theorem coded_tree (std : StandardApp V) (N d C S : V.obj) : ∃ T, CodedTree V N d C S T := by
  obtain ⟨T,rd⟩ := V.cut (tower V V.omega 3) (push N (push d (push C (V.env S))))
    (fun z => (∃ i, V.mem i V.omega ∧ DigitWord V (z 1) i (z 0)) ∧
      ∃ w x, V.mem w (z 4) ∧ DigitWord V (z 1) V.omega x ∧
        CodesDigits V (z 2) (z 3) V.omega x w ∧ V.sub (z 0) x)
    (by unfold DigitWord CodesDigits; solveTree11121 std)
  refine ⟨T,fun v => (rd _).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨⟨i,mi,dv⟩,_⟩
  exact map_level (n:=0) dv.1 (V.omega_ord.1 _ mi) (fun _ m => (dv.1.2 _ m).1)

theorem coded_tree_closed (tr : CodedTree V N d C S T) : WordTree V N T := by
  intro w i v mw mi dv vw
  obtain ⟨_,z,x,mz,dx,cx,wx⟩ := (tr _).mp mw
  exact (tr _).mpr ⟨⟨i,mi,dv⟩,z,x,mz,dx,cx,fun _ m => wx _ (vw _ m)⟩

end
end IU11121.Spectra.FreshRows
