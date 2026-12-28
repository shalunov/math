import IU11121RowsTrialCount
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

theorem free_digit_count (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (ma : V.mem a V.omega)
    (da : BitDomain V d a I) (ja : JointBits V d a K)
    (de : BitDomain V d e B) (ea : V.sub e a) (df : DigitWord V N e f)
    (box : DigitBox V N a e f X) (sp : Space V a Y) (pr : V.Product X Y J)
    (fs : FiniteSet V X) (diff : Diff V.toSets K B U) (extra : Space V U A) :
    number V A ≤ number V J := by
  have sw := V.omega_ord.1 _ ma
  have bk' := joint_in de ja ea
  have uk : V.sub U K := fun _ m => ((diff _).mp m).1
  have fu := fin_sub (finite_joint bk.1 ma ja) uk
  obtain ⟨h,mh,fh⟩ := encode_digits std bk (join_sub (V:=V) ea sw) de df
  obtain ⟨R,rr⟩ := V.relate A J (push d (push C (push a (push I (V.env K)))))
    (fun z => ∃ x y g, z 1 = V.ordered x y ∧ V.Map g (z 6) V.two ∧
      V.sub (z 0) g ∧ JointCode V (z 2) (z 3) (z 4) (z 5) x y g)
    (by repeat' first | apply dJointCode std | apply liftgraph | apply D.sub | apply D.some | apply D.both | apply D.orderedEq | apply tTwo | apply tIndex)
  obtain ⟨p,mp,ev⟩ := select rr (by
    intro w mw
    obtain ⟨g,mg,hg,wg⟩ := merge bk' diff mh ((extra _).mp mw)
    obtain ⟨x,y,dx,my,⟨s,ms,sg,xs⟩,yg⟩ := decode_joint std sc bk sw da ja mg
    have hs := common_submap mh ms mg hg sg (bit_domain_mono de da ea)
    have fx := (code_sub bk ea sw de da df dx mh ms fh xs).mpr hs
    have mx := (box _).mpr ⟨dx.1,dx.2,fun _ m => map_at dx.1 (fx _ (df.1.2 _ m).2)⟩
    exact ⟨_,(pr _).mpr ⟨x,y,mx,(sp _).mpr my,rfl⟩,x,y,g,rfl,mg,wg,⟨s,ms,sg,xs⟩,yg⟩)
  apply (number_le (finite_space fu extra) (finite_prod fs (finite_space (finite_num V ma) sp) pr)).mp
  refine ⟨p,mp,?_⟩
  intro z w mz mw eq
  obtain ⟨x,y,g,xg,mg,zg,code⟩ := ev _ mz
  obtain ⟨u,v,t,ut,mt,wt,code'⟩ := ev _ mw
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) (xg.symm.trans (eq.trans ut))
  have mxy : V.mem (V.ordered x y) J := xg ▸ (mp.2 _ mz).1
  obtain ⟨mx,my⟩ := split_member pr mxy
  have dx : DigitWord V N a x := ⟨((box _).mp mx).1,((box _).mp mx).2.1⟩
  obtain rfl := (joint_code_eq bk sw da ja dx dx ((sp _).mp my) ((sp _).mp my)
    mg mt code code').mp rfl
  exact sub_unique ((extra _).mp mz) ((extra _).mp mw) mg zg wt

theorem relative_space_count (sp : Space V L Z) (sub : V.sub B K)
    (fin : FiniteSubset V.toSets K L) (small : Space V B H) (big : Space V K F)
    (diff : Diff V.toSets K B U) (extra : Space V U A) :
    number V F = number V H * number V A :=
  refine_count sp (fun _ m => m) sub fin diff (controls_space V Z B)
    (full_table sp (join_sub (V:=V) sub fin.1) small) (full_table sp fin.1 big) extra

end
end IU11121.Spectra.FreshRows
