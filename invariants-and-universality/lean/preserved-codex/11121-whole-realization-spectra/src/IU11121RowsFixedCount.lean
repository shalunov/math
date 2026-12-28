import IU11121RowsFixedOutput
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

theorem split_member (pr : V.Product X Y J) (xy : V.mem (V.ordered x y) J) :
    V.mem x X ∧ V.mem y Y := by
  obtain ⟨u,v,mu,mv,e⟩ := (pr _).mp xy
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
  exact ⟨mu,mv⟩

theorem corrected_count (std : StandardApp V) {k : Iℕ V} (ka : V.sub k.val a)
    (pr : V.Product X Y J) (sp : Space V a Y) (gj : V.sub G J) (hj : V.sub H J)
    (fj : FiniteSet V J)
    (corr : ∀ x y, V.mem x X → V.mem y Y → V.mem (V.ordered x y) G →
      ∃ z, V.mem (V.ordered x z) H ∧ FixOutput V r k.val a x y z) :
    number V G ≤ number V H * internalExp 2 k := by
  obtain ⟨D₀,s⟩ := V.map_space k.val V.two
  obtain ⟨A,pa⟩ := V.cartesian H D₀
  have fd := finite_space k.finite s
  have fh := fin_sub fj hj
  have val := prod_count fh fd pa
  rw [word_count k.finite s,number_val] at val
  rw [← val]
  apply (number_le (fin_sub fj gj) (finite_prod fh fd pa)).mp
  obtain ⟨R,rr⟩ := V.relate G A (push k.val (V.env a))
    (fun t => ∃ x y z b c, t 0 = V.ordered x y ∧ t 1 = V.ordered b c ∧ b = V.ordered x z ∧
      (∀ i, V.mem i (t 2) → V.app c i = V.app y i) ∧
      (∀ i, V.mem i (t 3) → ¬ V.mem i (t 2) → V.app z i = V.app y i))
    (by solveTree11121 std)
  apply disjoint_codes rr
  · intro w mw
    obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp (gj _ mw)
    obtain ⟨z,mz,_,keep⟩ := corr _ _ mx my mw
    obtain ⟨c,mc,eq⟩ := restrict_map ((sp _).mp my) ka
    exact ⟨_,(pa _).mpr ⟨_,_,mz,(s _).mpr mc,rfl⟩,x,y,z,_,c,rfl,rfl,rfl,eq,keep⟩
  rintro w v t mw mv _ ⟨x,y,z,b,c,u,wc,be,low,high⟩
    ⟨x',y',z',b',c',u',vc,be',low',high'⟩
  change w = V.ordered x y at u
  change v = V.ordered x' y' at u'
  change t = V.ordered b c at wc
  change t = V.ordered b' c' at vc
  subst w v
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (wc.symm.trans vc)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (be.symm.trans be')
  have my := (split_member pr (gj _ mw)).2
  have my' := (split_member pr (gj _ mv)).2
  refine congrArg _ (V.map_ext ((sp _).mp my) ((sp _).mp my') ?_)
  intro i mi
  by_cases ik : V.mem i k.val
  · exact (low _ ik).symm.trans (low' _ ik)
  exact (high _ mi ik).symm.trans (high' _ mi ik)

end
end IU11121.Spectra.FreshRows
