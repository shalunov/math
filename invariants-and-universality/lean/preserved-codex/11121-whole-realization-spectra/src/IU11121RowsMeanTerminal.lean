import IU11121RowsConditionalMean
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

variable {a₀ b₀ c₀ : V.obj → Iℕ V}

def TerminalRows (V : ZFCModel.{0}) (κ : Measured.Kind) (N T C J k : V.obj) (d : Iℕ V) :=
  ∀ s, V.mem s T → Node V.toSets κ N s k → ∃ G, V.sub G J ∧
    number V J * d ≤ number V G * (d+1) ∧
    ∀ j, V.mem j G → ∀ x, V.mem x T → V.sub s x → ¬V.mem x (V.app C j)

theorem terminal_survival (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    (tr : Truncation V κ N p T f t l) (ms : V.mem s T) (d : Iℕ V)
    (good : ∀ x, V.mem x T → V.sub s x → ¬V.mem x B) :
    Survives V κ Φ N p B l s (amountAt V f s*(d+1)).val (number V t*(d+1)).val := by
  obtain ⟨U,q,sl,tq,qp⟩ := slice_tree tree ms
  obtain ⟨u,tu,ev⟩ := slice_truncation sl tr
  refine .inr ⟨q,U,⟨tq,qp,?_,?_⟩,?_⟩
  · intro x k n g P mx cell
    let a : Iℕ V := ⟨n,(cell_data tq mx cell).2.1.1⟩
    exact ⟨n,g,P,_,(slice_cell sl mx).mp cell,plus_spec a 1,
      ProductSpace.N.sub.mp (plus_incr a ProductSpace.N.one_pos).le⟩
  · intro x k mx _ _
    exact good _ ((sl.1 _).mp mx).1 ((sl.1 _).mp mx).2
  apply (attain_read tq.2.1).mpr
  refine ⟨u,t,tu,?_⟩
  rw [ev _ tq.2.1]
  exact le_of_eq (by unfold amountAt;ring)

theorem mean_terminal (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {d k : Iℕ V} (tr : Truncation V κ N p T f t l)
    (fj : FiniteSet V J) (endRows : TerminalRows V κ N T (V.app B k.val) J k.val d) :
    MeanBound V κ Φ N p T B l J (number V J).val d.val t f k.val := by
  let b := number V t * (d+1)
  refine ⟨d.val,b.val,V.empty,?_,?_⟩
  · nth_rw 1 [← num_recover tr.2.1]
    exact (numbers_iff (k:=k) (e:=0)).mpr ⟨times_pos (trunc_pos tr) (next_pos d),
      by unfold b;ring,by rw [mul_zero];exact ProductSpace.N.nonneg _⟩
  intro s ms ns
  obtain ⟨G,sj,size,ok⟩ := endRows _ ms ns
  let w := amountAt V f s
  let c := w*(d+1)
  obtain ⟨R,rr⟩ := V.relate J V.omega (push G (push c.val (V.env V.empty)))
    (fun z => (V.mem (z 0) (z 2) → z 1 = z 3) ∧ (¬ V.mem (z 0) (z 2) → z 1 = z 4))
    (by sets16410)
  obtain ⟨h,mh,ev⟩ := select rr (by
    intro j _
    by_cases mj : V.mem j G
    · exact ⟨_,c.num,fun _ => rfl,fun no => (no mj).elim⟩
    exact ⟨_,V.laws.infinity.1.1,fun m => (mj m).elim,fun _ => rfl⟩)
  have val (j) (mj : V.mem j J) :
      (V.mem j G → V.app h j = c.val) ∧ (¬ V.mem j G → V.app h j = V.empty) := ev _ mj
  refine ⟨h,_,_,(tr.1.2 _ ms).2,rfl,?_⟩
  rw [← num_recover (tr.1.2 _ ms).1]
  apply (row_estimate fj (e:=0)).mpr
  refine ⟨⟨mh,?_⟩,?_⟩
  · intro j mj
    by_cases gj : V.mem j G
    · rw [(val _ mj).1 gj]
      exact ⟨ProductSpace.N.sub.mp (mul_le_mul_of_nonneg_right (trunc_bound tr ms)
        (ProductSpace.N.nonneg (d+1))),terminal_survival tree tr ms d (ok _ gj)⟩
    rw [(val _ mj).2 gj]
    exact ⟨fun _ m => (V.laws.empty_spec _ m).elim,.inl rfl⟩
  obtain ⟨u,tu,onG,offG⟩ := tally_exception (fin_sub fj sj) sj c
  have eq : unitTotal V J h = number V G * c := by
    apply tally_unique (unit_tally fj mh).1
    apply tally_congr tu
    intro j mj
    by_cases gj : V.mem j G
    · rw [onG _ gj,amountAt,(val _ mj).1 gj,number_val]
    rw [offG _ gj,amountAt,(val _ mj).2 gj,number_zero]
  rw [eq,mul_zero,add_zero]
  calc
    _ = (number V J*d)*w := by unfold w amountAt;ring
    _ ≤ (number V G*(d+1))*w := mul_le_mul_of_nonneg_right size (ProductSpace.N.nonneg _)
    _ = _ := by unfold c; ring

end
end IU11121.Spectra.FreshRows
