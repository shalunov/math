import IU11121RowsGraphLinks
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

theorem graph_mask_inputs (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets .star Φ N p T r) {a k : Iℕ V}
    (ob : GraphObstructions V N T a.val h L X Y B) (pr : V.Product X Y J)
    (fx : FiniteSet V X) (sp : Space V a.val Y) (fy : FiniteSet V Y)
    (ka : V.mem k.val a.val) (var : VariableDigit V X (V.app N k.val) k.val)
    (s : V.obj) :
    ∃ d pt, MaskInputs V N k.val J d (V.app B k.val) (V.app B (k+1).val) T s pt := by
  obtain ⟨d,flip,sw⟩ := bit_toggle sp ka
  obtain ⟨f,mf,ef⟩ := lift_toggle pr flip
  obtain ⟨π,mπ,ev⟩ := input_projection pr
  let pt (j) := V.app (V.app π j) k.val
  refine ⟨f,pt,mf,?_,?_⟩
  · intro j mj
    obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mj
    have py : pt (V.ordered x y) = V.app x k.val := by unfold pt;rw [ev _ _ mx my]
    rw [py,ef _ _ mx my]
    refine ⟨var.1 _ mx,?_⟩
    obtain ⟨same,ne⟩ := sw _ my
    have mm := (flip.1.2 _ my).1
    rcases ne with ⟨zero,one⟩|⟨one,zero⟩
    · left
      intro v cv
      exact ⟨fun bit => graph_next_link tree ob mx my my cv
          (fun _ => bit.trans zero.symm) (fun _ _ _ => rfl),
        fun bit => graph_next_link tree ob mx mm my cv (fun _ => bit.trans one.symm) same⟩
    right
    intro v cv
    exact ⟨fun bit => graph_next_link tree ob mx mm my cv (fun _ => bit.trans zero.symm) same,
      fun bit => graph_next_link tree ob mx my my cv (fun _ => bit.trans one.symm) (fun _ _ _ => rfl)⟩
  intro u sub
  obtain ⟨E,rd,small⟩ := variable_frequency std fx (finite_num V (sc.2.1.2 _ k.num).1) var sub
  obtain ⟨A,pa⟩ := V.cartesian E Y
  have fe := fin_sub fx (show V.sub E X from fun _ m => ((rd _).mp m).1)
  refine ⟨A,?_,?_⟩
  · intro j
    constructor
    · intro mj
      obtain ⟨x,y,mx,my,rfl⟩ := (pa _).mp mj
      obtain ⟨tx,bad⟩ := (rd _).mp mx
      exact ⟨(pr _).mpr ⟨_,_,tx,my,rfl⟩,by unfold pt;rw [ev _ _ tx my];exact bad⟩
    rintro ⟨mj,bad⟩
    obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mj
    unfold pt at bad
    rw [ev _ _ mx my] at bad
    exact (pa _).mpr ⟨_,_,(rd _).mpr ⟨mx,bad⟩,my,rfl⟩
  rw [prod_count fe fy pa,prod_count fx fy pr,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right small (ProductSpace.N.nonneg _)

theorem graph_system (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (tree : InternalTree.Tree V.toSets .star Φ N p T r)
    {a k h : Iℕ V} (nd : Node V.toSets .star N r k.val)
    (box : DigitBox V N a.val e f X) (ea : V.sub e a.val) (ek : V.sub e k.val)
    (ah : a ≤ h) (sp : Space V a.val Y) (pr : V.Product X Y J)
    (labels : HalfLabels V .star N T h.val X L)
    (ob : GraphObstructions V N T a.val h.val L X Y B) :
    MeanSystem V .star N T B J h 1 := by
  have fy := finite_space a.finite sp
  refine ⟨finite_prod labels.1 fy pr,graph_terminal labels ob pr fy ah sc,?_⟩
  intro i lt s ms ns
  refine ⟨graph_fresh ob pr ns lt,?_⟩
  by_cases ia : V.mem i.val a.val
  · have ei := join_sub (V:=V) ek (length_sub nd ns (tree.2.2 _ ms).1)
    have no : ¬ V.mem i.val e := fun m => lt_irrefl i (ProductSpace.N.lt.mpr (ei _ m))
    have var := variable_digit std sc box ea ia i.num no
    exact .inr ⟨rfl,graph_mask_inputs std sc tree ob pr labels.1 sp fy ia var s⟩
  left
  intro j mj v cv
  obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp mj
  exact graph_next_link tree ob mx my my cv (fun m => (ia m).elim) (fun _ _ _ => rfl)

end
end IU11121.Spectra.FreshRows
