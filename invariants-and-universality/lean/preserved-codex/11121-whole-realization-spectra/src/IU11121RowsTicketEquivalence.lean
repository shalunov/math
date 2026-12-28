import IU11121RowsChildTickets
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

theorem ticket_equivalence (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (wt : WordTickets V κ N T f s k X)
    (ct : ChildTickets V κ N T f s k h S) (rd : BelowMask V X h Y) :
    V.Equinum S Y := by
  obtain ⟨r,hr⟩ := V.relate S Y (V.env k)
    (fun z => ∃ v i, z 0 = V.ordered v i ∧ z 1 = V.ordered (V.app v (z 2)) i)
    (by solveTree11121 std)
  obtain ⟨a,ma,ev⟩ := select hr (by
    intro x mx
    obtain ⟨v,i,ch,hv,mi,rfl⟩ := (ct _).mp mx
    exact ⟨_,(below_pair rd).mpr ⟨(wt _).mpr ⟨v,i,ch,mi,rfl⟩,hv⟩,v,i,rfl,rfl⟩)
  have eq (v i) (mi : V.mem (V.ordered v i) S) :
      V.app a (V.ordered v i) = V.ordered (V.app v k) i := by
    obtain ⟨w,j,e,t⟩ := ev _ mi
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (show V.ordered v i = V.ordered w j from e)
    exact t
  refine ⟨a,ma,?_,?_⟩
  · intro x y mx my e
    obtain ⟨v,i,cv,_,_,rfl⟩ := (ct _).mp mx
    obtain ⟨u,j,cu,_,_,rfl⟩ := (ct _).mp my
    rw [eq _ _ mx,eq _ _ my] at e
    obtain ⟨ve,rfl⟩ := ordered_inj (M:=V) e
    rw [child_unique sc nd cv cu ve]
  intro y my
  obtain ⟨v,i,ch,mi,rfl⟩ := (wt _).mp ((rd _).mp my).1
  have mem := (ct _).mpr ⟨v,i,ch,((below_pair rd).mp my).2,mi,rfl⟩
  exact ⟨_,mem,eq _ _ mem⟩

theorem local_ratio (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (wt : WordTickets V κ N T f s k X)
    (fx : FiniteSet V X) (fs : FiniteSet V (V.app f s))
    (sp : Space V (arity V.toSets κ N k) F)
    (ms : Mask V.toSets (arity V.toSets κ N k) h)
    (rd : ∀ w, V.mem w D ↔ V.Map w (arity V.toSets κ N k) V.two ∧ V.sub h w)
    (ct : ChildTickets V κ N T f s k h S) (pr : V.Product D (V.app f s) A) :
    V.AtMost A S ↔ number V F * number V (V.app f s) ≤ weightBelow V X h := by
  obtain ⟨Y,by'⟩ := below_exists V X h
  have eq := ticket_equivalence std sc nd wt ct by'
  have fm := (show Iℕ V from ⟨_,arity_number sc κ nd.1⟩).finite
  have fy := fin_sub fx (show V.sub Y X from fun _ l => ((by' _).mp l).1)
  have ft := finite_of_bound (show V.AtMost S Y from ⟨eq.choose,eq.choose_spec.1,eq.choose_spec.2.1⟩) fy
  have cy : ∀ w, V.mem w D ↔ V.mem w F ∧ V.sub h w := fun w => by rw [rd,sp]
  have fd := fin_sub (finite_space fm sp) (show V.sub D F from fun _ l => ((cy _).mp l).1)
  rw [number_le (finite_prod fd fs pr) ft,prod_count fd fs pr,
    (number_eq ft fy).mp eq,weight_read by',← cylinder_volume fm sp ms cy,
    mul_right_comm (number V D)]
  have ep := exp_pos (two_positive V) (number V h)
  exact ⟨fun l => mul_le_mul_of_nonneg_right l ep.le,fun l => cancel_pos_right l ep⟩

theorem local_equivalence (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (nd : Node V.toSets κ N s k) (wt : WordTickets V κ N T f s k X)
    (fx : FiniteSet V X) (fs : FiniteSet V (V.app f s))
    (bd : ∀ v, V.mem v T → V.sub (V.app f v) b)
    (sp : Space V (arity V.toSets κ N k) F) :
    LocalBound V.toSets κ N T f s k g ↔
      ∀ h, Check V.toSets κ N k g h → number V F * number V (V.app f s) ≤ weightBelow V X h := by
  constructor
  · intro bound h test
    obtain ⟨D,S,rd,ct,A,pr,le⟩ := bound _ test
    exact (local_ratio std sc nd wt fx fs sp test.1 rd ct pr).mp le
  intro le h test
  obtain ⟨D,ce⟩ := V.cut F (V.env h) (fun z => V.sub (z 1) (z 0)) (by sets16410)
  have rd : ∀ w, V.mem w D ↔ V.Map w (arity V.toSets κ N k) V.two ∧ V.sub h w :=
    fun w => by rw [ce,sp];rfl
  obtain ⟨S,ct⟩ := child_tickets std κ bd N s k h
  obtain ⟨A,pr⟩ := V.cartesian D (V.app f s)
  exact ⟨D,S,rd,ct,A,pr,(local_ratio std sc nd wt fx fs sp test.1 rd ct pr).mpr (le _ test)⟩

end
end IU11121.Spectra.FreshRows
