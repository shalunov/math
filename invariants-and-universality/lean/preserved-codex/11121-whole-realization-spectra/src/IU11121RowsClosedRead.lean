import IU11121RowsDigitTree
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

theorem branch_returns (std : StandardApp V)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (P : Data V J Z b c g μ) (closed : ProductClosed V Z c S)
    (tr : CodedTree V N d C S T)
    (dx : DigitWord V N V.omega x) (mw : V.Map w J V.two)
    (code : CodesDigits V d C V.omega x w) (br : BranchOf V x T) : V.mem w S := by
  obtain ⟨O,⟨F,mf,_,un⟩,df⟩ := closed
  have wz := (P.alg.1 _).mpr mw
  refine (df _).mpr ⟨wz,?_⟩
  intro hit
  obtain ⟨n,mn,m⟩ := (un _).mp hit
  obtain ⟨_,U,fin,ctl⟩ := (P.led.1 _).mp (mf.2 _ mn).1
  obtain ⟨e,B,me,de,ub⟩ := bit_bound std bk db fin
  have ew := V.omega_ord.1 _ me
  obtain ⟨v,dv,vx⟩ := restrict_digits dx ew
  obtain ⟨_,z,y,mz,dy,cy,vy⟩ := (tr _).mp (br _ _ me dv.1 vx)
  obtain ⟨zz,no⟩ := (df _).mp mz
  obtain ⟨s,ms,cs⟩ := encode_digits std bk ew de dv
  have sw := (code_sub bk ew (fun _ l => l) de db dv dx ms mw cs code).mp vx
  have mapz := (P.alg.1 _).mp zz
  have sz := (code_sub bk ew (fun _ l => l) de db dv dy ms mapz cs cy).mp vy
  apply no
  refine (un _).mpr ⟨n,mn,(ctl w z wz zz ?_).mp m⟩
  intro i h mi
  have eq := (map_at mw (sw _ (ms.2 _ (ub _ mi)).2)).trans
    (map_at mapz (sz _ (ms.2 _ (ub _ mi)).2)).symm
  exact ⟨fun edge => (eq.symm.trans (map_at mw edge)) ▸ (mapz.2 _ (fin.1 _ mi)).2,
    fun edge => (eq.trans (map_at mapz edge)) ▸ (mw.2 _ (fin.1 _ mi)).2⟩

theorem digit_box_finite (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (ma : V.mem a V.omega) (box : DigitBox V N a e f X) : FiniteSet V X := by
  obtain ⟨Y,by',fy⟩ := digit_box std sc (a:=⟨a,ma⟩) e f
  rw [V.laws.ext X Y (fun x => (box _).trans (by' _).symm)]
  exact fy

theorem cylinder_code_count (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (sp : Space V J Z) (de : BitDomain V d e B)
    (df : DigitWord V N e f) (mh : V.Map h B V.two) (fh : CodesDigits V d C e f h)
    (cy : Cylinder V.toSets Z B h D)
    (ma : V.mem a V.omega) (ea : V.sub e a) (da : BitDomain V d a I)
    (box : DigitBox V N a e f X) (tab : Table V I D U) :
    number V X ≤ number V U := by
  have aw := V.omega_ord.1 _ ma
  have ij := bit_domain_mono da db aw
  have bi := bit_domain_mono de da ea
  have dx (x) (mx : V.mem x X) : DigitWord V N a x := ⟨((box _).mp mx).1,((box _).mp mx).2.1⟩
  obtain ⟨R,rr⟩ := V.relate X U (push d (push C (V.env a)))
    (fun z => CodesDigits V (z 2) (z 3) (z 4) (z 0) (z 1)) (by apply dCodesDigits std)
  obtain ⟨p,mp,read⟩ := select rr (by
    intro x mx
    obtain ⟨u,mu,cx⟩ := encode_digits std bk aw da (dx _ mx)
    have fx : V.sub f x := by
      intro z mz
      obtain ⟨i,mi,rfl⟩ := df.1.1 _ mz
      rw [← ((box _).mp mx).2.2 _ mi]
      exact ((dx _ mx).1.2 _ (ea _ mi)).2
    have hu := (code_sub bk ea aw de da df (dx _ mx) mh mu fh cx).mp fx
    obtain ⟨w,mw,val⟩ := pad (V:=V) ij mu
    have uw := (graph_sub mu mw ij).mpr (fun _ m => (val _ (ij _ m)).1 m)
    have hw := (graph_sub mh mw (join_sub (V:=V) bi ij)).mp (join_sub (V:=V) hu uw)
    exact ⟨u,(tab _).mpr ⟨mu,w,(cy _).mpr ⟨(sp _).mpr mw,hw⟩,uw⟩,cx⟩)
  apply (number_le (digit_box_finite std sc ma box) (table_small (finite_bits bk ma da) tab)).mp
  exact ⟨p,mp,fun _ _ mx my eq => (code_unique bk aw da (dx _ mx) (dx _ my)
    ((tab _).mp (mp.2 _ mx).1).1 ((tab _).mp (mp.2 _ my).1).1 (read _ mx) (read _ my)).mpr eq⟩

end
end IU11121.Spectra.FreshRows
