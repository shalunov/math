import IU11121RowsJointCode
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

theorem joint_code_sub (bk : DigitBook V N d C) (ab : V.sub a b) (sub : V.sub b V.omega)
    (da : BitDomain V d a I) (db : BitDomain V d b J)
    (ja : JointBits V d a K) (jb : JointBits V d b L)
    (dx : DigitWord V N a x) (du : DigitWord V N b u)
    (my : V.Map y a V.two) (mv : V.Map v b V.two)
    (mf : V.Map f K V.two) (mg : V.Map g L V.two)
    (xf : JointCode V d C a I x y f) (ug : JointCode V d C b J u v g) :
    V.sub x u ∧ V.sub y v ↔ V.sub f g := by
  obtain ⟨⟨s,ms,sf,xs⟩,yf⟩ := xf
  obtain ⟨⟨t,mt,tg,ut⟩,vg⟩ := ug
  have st := code_sub bk ab sub da db dx du ms mt xs ut
  have kl := joint_mono ja jb ab
  constructor
  · rintro ⟨xu,yv⟩
    rw [graph_sub mf mg kl]
    intro z mz
    obtain ⟨i,j,mi,mj,rfl⟩ := (ja _).mp mz
    rcases (V.mem_succ _ _).mp mj with lt|rfl
    · have m := (ms.2 _ ((da _).mpr ⟨i,j,mi,lt,rfl⟩)).2
      exact (map_at mg (tg _ (st.mp xu _ m))).trans (map_at mf (sf _ m)).symm
    exact (vg _ (ab _ mi)).trans ((map_at mv (yv _ (my.2 _ mi).2)).trans (yf _ mi).symm)
  intro fg
  refine ⟨st.mpr (common_submap ms mt mg (fun _ m => fg _ (sf _ m)) tg (bit_domain_mono da db ab)),
    (graph_sub my mv ab).mpr ?_⟩
  intro i mi
  exact (vg _ (ab _ mi)).symm.trans (((graph_sub mf mg kl).mp fg _ (joint_out ja mi)).trans (yf _ mi))

theorem joint_code_eq (bk : DigitBook V N d C) (sub : V.sub a V.omega)
    (da : BitDomain V d a I) (ja : JointBits V d a K)
    (dx : DigitWord V N a x) (du : DigitWord V N a u)
    (my : V.Map y a V.two) (mv : V.Map v a V.two)
    (mf : V.Map f K V.two) (mg : V.Map g K V.two)
    (xf : JointCode V d C a I x y f) (ug : JointCode V d C a I u v g) :
    V.ordered x y = V.ordered u v ↔ f = g := by
  have h := joint_code_sub bk (fun _ m => m) sub da da ja ja dx du my mv mf mg xf ug
  have k := joint_code_sub bk (fun _ m => m) sub da da ja ja du dx mv my mg mf ug xf
  constructor
  · intro e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) e
    exact V.laws.ext _ _ fun _ => ⟨h.mp ⟨fun _ m => m,fun _ m => m⟩ _,
      k.mp ⟨fun _ m => m,fun _ m => m⟩ _⟩
  rintro rfl
  obtain ⟨xu,yv⟩ := h.mpr (fun _ m => m)
  obtain ⟨ux,vy⟩ := k.mpr (fun _ m => m)
  rw [V.laws.ext _ _ (fun _ => ⟨xu _,ux _⟩),V.laws.ext _ _ (fun _ => ⟨yv _,vy _⟩)]

end
end IU11121.Spectra.FreshRows
