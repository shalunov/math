import IU11121RowsDigitEncode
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

theorem bit_domain_mono (dom : BitDomain V d a J) (dom' : BitDomain V d b K)
    (ab : V.sub a b) : V.sub J K := by
  intro z mz
  obtain ⟨i,j,mi,mj,eq⟩ := (dom _).mp mz
  exact (dom' _).mpr ⟨i,j,ab _ mi,mj,eq⟩

theorem finite_bits (bk : DigitBook V N d C) (ma : V.mem a V.omega)
    (dom : BitDomain V d a J) : FiniteSet V J := by
  obtain ⟨p,mp,read⟩ := restrict_map bk.1 (V.omega_ord.1 _ ma)
  obtain ⟨b,bound⟩ := numeric_image_bound (finite_num V ma) mp
  obtain ⟨K,pr⟩ := V.cartesian a b.val
  apply fin_sub (finite_prod (finite_num V ma) b.finite pr)
  intro z mz
  obtain ⟨i,j,mi,mj,eq⟩ := (dom _).mp mz
  have hi := bound i mi
  rw [read _ mi] at hi
  exact (pr _).mpr ⟨i,j,mi,(ord_mem V.omega_ord b.num).1 _ hi _ mj,eq⟩

theorem code_sub (bk : DigitBook V N d C) (ab : V.sub a b) (sub : V.sub b V.omega)
    (dom : BitDomain V d a J) (dom' : BitDomain V d b K)
    (dx : DigitWord V N a x) (dy : DigitWord V N b y)
    (mf : V.Map f J V.two) (mg : V.Map g K V.two)
    (xf : CodesDigits V d C a x f) (yg : CodesDigits V d C b y g) :
    V.sub x y ↔ V.sub f g := by
  rw [graph_sub mf mg (bit_domain_mono dom dom' ab)]
  constructor
  · intro xy z mz
    obtain ⟨i,j,mi,mj,rfl⟩ := (dom _).mp mz
    obtain ⟨F,sp,mc,inj,_⟩ := bk.2.2 i (sub _ (ab _ mi))
    obtain ⟨u,mu,cu,uf⟩ := xf i mi
    obtain ⟨v,mv,cv,vg⟩ := yg i (ab _ mi)
    have eq := map_at dy.1 (xy _ (dx.1.2 _ mi).2)
    obtain rfl := inj _ _ ((sp _).mpr mv) ((sp _).mpr mu)
      ((map_at mc cv).trans (eq.trans (map_at mc cu).symm))
    exact (vg _ mj).trans (uf _ mj).symm
  intro agree z mz
  obtain ⟨i,mi,rfl⟩ := dx.1.1 _ mz
  obtain ⟨F,sp,mc,_,_⟩ := bk.2.2 i (sub _ (ab _ mi))
  obtain ⟨u,mu,cu,uf⟩ := xf i mi
  obtain ⟨v,mv,cv,vg⟩ := yg i (ab _ mi)
  have uv : v = u := by
    apply V.map_ext mv mu
    intro j mj
    exact (vg _ mj).symm.trans ((agree _ ((dom _).mpr ⟨i,j,mi,mj,rfl⟩)).trans (uf _ mj))
  subst v
  rw [← map_at mc cu,map_at mc cv]
  exact (dy.1.2 _ (ab _ mi)).2

theorem code_unique (bk : DigitBook V N d C) (sub : V.sub a V.omega)
    (dom : BitDomain V d a J)
    (dx : DigitWord V N a x) (dy : DigitWord V N a y)
    (mf : V.Map f J V.two) (mg : V.Map g J V.two)
    (xf : CodesDigits V d C a x f) (yg : CodesDigits V d C a y g) :
    x = y ↔ f = g := by
  have h := code_sub bk (fun _ m => m) sub dom dom dx dy mf mg xf yg
  have k := code_sub bk (fun _ m => m) sub dom dom dy dx mg mf yg xf
  constructor
  · rintro rfl
    exact V.laws.ext _ _ fun _ => ⟨h.mp (fun _ m => m) _,k.mp (fun _ m => m) _⟩
  rintro rfl
  exact V.laws.ext _ _ fun _ => ⟨h.mpr (fun _ m => m) _,k.mpr (fun _ m => m) _⟩

end
end IU11121.Spectra.FreshRows
