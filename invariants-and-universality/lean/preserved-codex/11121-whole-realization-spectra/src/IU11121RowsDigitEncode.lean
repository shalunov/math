import IU11121RowsDigitBook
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

def DigitWord (V : ZFCModel.{0}) (N a x : V.obj) :=
  V.Map x a V.omega ∧ ∀ i, V.mem i a → V.mem (V.app x i) (V.app N i)

def CodesDigits (V : ZFCModel.{0}) (d C a x f : V.obj) :=
  ∀ i, V.mem i a → ∃ w, V.Map w (V.app d i) V.two ∧ V.atPair (V.app C i) w (V.app x i) ∧
    ∀ j, V.mem j (V.app d i) → V.app f (V.ordered i j) = V.app w j

theorem dCodesDigits (std : StandardApp V) (d C a x f : Nat) :
    V.D (fun z => CodesDigits V (z d) (z C) (z a) (z x) (z f)) := by
  unfold CodesDigits
  solveTree11121 std

theorem encode_digits (std : StandardApp V) (bk : DigitBook V N d C) (sub : V.sub a V.omega)
    (dom : BitDomain V d a J) (dx : DigitWord V N a x) :
    ∃ f, V.Map f J V.two ∧ CodesDigits V d C a x f := by
  obtain ⟨R,rr⟩ := V.relate J V.two (push d (push C (V.env x)))
    (fun z => ∃ i j w, z 0 = V.ordered i j ∧ V.Map w (V.app (z 2) i) V.two ∧
      V.atPair (V.app (z 3) i) w (V.app (z 4) i) ∧ z 1 = V.app w j)
    (by solveTree11121 std)
  obtain ⟨f,mf,ev⟩ := select rr (by
    intro z mz
    obtain ⟨i,j,mi,mj,eq⟩ := (dom _).mp mz
    obtain ⟨F,sp,mc,_,onto⟩ := bk.2.2 i (sub _ mi)
    obtain ⟨w,mw,tw⟩ := onto _ (dx.2 i mi)
    have mw' := (sp _).mp mw
    exact ⟨_,(mw'.2 _ mj).1,i,j,w,eq,mw',tw ▸ (mc.2 _ mw).2,rfl⟩)
  refine ⟨f,mf,?_⟩
  intro i mi
  obtain ⟨F,sp,mc,inj,onto⟩ := bk.2.2 i (sub _ mi)
  obtain ⟨w,mw,tw⟩ := onto _ (dx.2 i mi)
  refine ⟨w,(sp _).mp mw,tw ▸ (mc.2 _ mw).2,?_⟩
  intro j mj
  obtain ⟨i',j',u,eq,mu,tu,out⟩ := ev _ ((dom _).mpr ⟨i,j,mi,mj,rfl⟩)
  obtain ⟨rfl,rfl⟩ := ordered_inj (M:=V) eq
  obtain rfl := inj _ _ ((sp _).mpr mu) mw ((map_at mc tu).trans tw.symm)
  exact out

theorem decode_digits (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (sub : V.sub a V.omega)
    (dom : BitDomain V d a J) (mf : V.Map f J V.two) :
    ∃ x, DigitWord V N a x ∧ CodesDigits V d C a x f := by
  obtain ⟨R,rr⟩ := V.relate a V.omega (push d (push C (push f (V.env N))))
    (fun z => V.mem (z 1) (V.app (z 5) (z 0)) ∧ ∃ w, V.Map w (V.app (z 2) (z 0)) V.two ∧
      V.atPair (V.app (z 3) (z 0)) w (z 1) ∧ ∀ j, V.mem j (V.app (z 2) (z 0)) →
        V.app (z 4) (V.ordered (z 0) j) = V.app w j)
    (by solveTree11121 std)
  obtain ⟨x,mx,ev⟩ := select rr (by
    intro i mi
    obtain ⟨F,sp,mc,_,_⟩ := bk.2.2 i (sub _ mi)
    obtain ⟨S,ss⟩ := V.relate (V.app d i) V.two (push f (V.env i))
      (fun z => V.app (z 2) (V.ordered (z 3) (z 0)) = z 1) (by solveTree11121 std)
    obtain ⟨w,mw,ew⟩ := select ss (fun j mj => ⟨_,(mf.2 _ ((dom _).mpr ⟨i,j,mi,mj,rfl⟩)).1,rfl⟩)
    have cw := mc.2 _ ((sp _).mpr mw)
    exact ⟨_,V.omega_ord.1 _ (sc.2.1.2 _ (sub _ mi)).1 _ cw.1,cw.1,w,mw,cw.2,ew⟩)
  exact ⟨x,⟨mx,fun _ m => (ev _ m).1⟩,fun _ m => (ev _ m).2⟩

end
end IU11121.Spectra.FreshRows
