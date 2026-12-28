import IU11121RowsTrialEvent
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

theorem trial_count (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (cp : InternalTree.Condition V.toSets κ Φ N p) (ok : side = true → κ = .star)
    (tree : InternalTree.Tree V.toSets κ Φ N p T r)
    {k a : Iℕ V} (nd : Node V.toSets κ N r k.val)
    (large : 16 ≤ internalExp 2 k) (norm : MinNorm V p T (1:Iℕ V).val)
    (mass : Sustains V κ N p T r (1:Iℕ V).val (2:Iℕ V).val)
    (box : DigitBox V N a.val e f X) (ek : V.sub e k.val)
    (ka : k ≤ a) (sp : Space V a.val Y) (pr : V.Product X Y J)
    (fin : FiniteSet V X) (amp : AmpleWords V κ Φ N p E X) :
    ∃ G, V.sub G J ∧ number V J ≤ (8*internalExp 2 k)*number V G ∧
      ∀ x y, V.mem (V.ordered x y) G → PassWord V κ side Φ N p T r E a.val x y := by
  cases side
  · obtain ⟨H,sub,sz,pass⟩ := ordinary_trial std sc cp tree nd large norm mass ka fin amp
    obtain ⟨G,prod⟩ := V.cartesian H Y
    refine ⟨G,?_,?_,?_⟩
    · intro z mz
      obtain ⟨x,y,mx,my,eq⟩ := (prod _).mp mz
      exact (pr _).mpr ⟨x,y,sub _ mx,my,eq⟩
    · have fy := finite_space a.finite sp
      rw [prod_count fin fy pr,prod_count (fin_sub fin sub) fy prod]
      calc
        _ ≤ 8 * number V H * number V Y := mul_le_mul_of_nonneg_right sz (ProductSpace.N.nonneg _)
        _ = (8 * 1) * (number V H * number V Y) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ge_one (exp_pos (two_positive V) k)) (ProductSpace.N.nonneg _)) (ProductSpace.N.nonneg _)
    intro x y mxy
    obtain ⟨B,cuts,rd⟩ := pass x (split_member prod mxy).1
    exact ⟨B,cuts,fun _ m n no => ⟨(rd _ m n no).1,rfl⟩⟩
  obtain rfl := ok rfl
  obtain ⟨G,sub,sz,pass⟩ := graph_trial std sc cp tree nd large norm mass box ek ka sp pr fin amp
  exact ⟨G,sub,sz.trans_eq (by ring),pass⟩

theorem table_captures (std : StandardApp V) (bk : DigitBook V N d C)
    (ma : V.mem a V.omega) (da : BitDomain V d a I) (ja : JointBits V d a K)
    (jb : JointBits V d V.omega L) (space : Space V L Z)
    (box : DigitBox V N a e f X) (sp : Space V a Y) (pr : V.Product X Y J)
    (fs : FiniteSet V X) (sub : V.sub G J)
    (pass : ∀ x y, V.mem (V.ordered x y) G → PassWord V κ side Φ N p T r E a x y)
    (ev : TrialEvent V κ side Φ N p T r E d C a I K Z S V.one (16:Iℕ V).val)
    (tab : Table V K S A) : number V G ≤ number V A := by
  have sw := V.omega_ord.1 _ ma
  have kl := joint_mono ja jb sw
  apply (number_le (fin_sub (finite_prod fs (finite_space (finite_num V ma) sp) pr) sub)
    (table_small (finite_joint bk.1 ma ja) tab)).mp
  obtain ⟨R,rr⟩ := V.relate G A (push d (push C (push a (V.env I))))
    (fun z => ∃ x y, z 0 = V.ordered x y ∧ JointCode V (z 2) (z 3) (z 4) (z 5) x y (z 1))
    (by repeat' first | apply dJointCode std | apply D.some | apply D.both | apply D.orderedEq)
  have dx (x) (mx : V.mem x X) : DigitWord V N a x := ⟨((box _).mp mx).1,((box _).mp mx).2.1⟩
  obtain ⟨h,mh,read⟩ := select rr (by
    intro z mz
    obtain ⟨x,y,mx,my,rfl⟩ := (pr _).mp (sub _ mz)
    obtain ⟨g,mg,code⟩ := encode_joint std bk sw da ja (dx _ mx) ((sp _).mp my)
    obtain ⟨w,mw,val⟩ := pad (V:=V) kl mg
    have gw := (graph_sub mg mw kl).mpr (fun _ m => (val _ (kl _ m)).1 m)
    have ms := (ev _).mpr ⟨(space _).mpr mw,x,y,g,dx _ mx,(sp _).mp my,mg,gw,code,pass _ _ mz⟩
    exact ⟨g,(tab _).mpr ⟨mg,w,ms,gw⟩,x,y,rfl,code⟩)
  refine ⟨h,mh,?_⟩
  intro z w mz mw eq
  obtain ⟨x,y,rfl,xf⟩ := read _ mz
  obtain ⟨u,v,rfl,ug⟩ := read _ mw
  obtain ⟨mx,my⟩ := split_member pr (sub _ mz)
  obtain ⟨mu,mv⟩ := split_member pr (sub _ mw)
  exact (joint_code_eq bk sw da ja (dx _ mx) (dx _ mu) ((sp _).mp my) ((sp _).mp mv)
    ((tab _).mp (mh.2 _ mz).1).1 ((tab _).mp (mh.2 _ mw).1).1 xf ug).mpr eq

end
end IU11121.Spectra.FreshRows
