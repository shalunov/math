import IU11121RowsClosedRead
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

theorem inside_code_count (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J)
    (sp : Space V J Z) (de : BitDomain V d e B)
    (df : DigitWord V N e f) (mh : V.Map h B V.two) (fh : CodesDigits V d C e f h)
    (cy : Cylinder V.toSets Z B h D)
    (ma : V.mem a V.omega) (ea : V.sub e a) (da : BitDomain V d a I)
    (box : DigitBox V N a e f X) (tr : CodedTree V N d C S T)
    (cap : Intersection V.toSets D S H) (tab : Table V I H U)
    (xy : Intersection V.toSets X T Y) : number V U ≤ number V Y := by
  have aw := V.omega_ord.1 _ ma
  have bi := bit_domain_mono de da ea
  have dx (x) (mx : V.mem x Y) : DigitWord V N a x := by
    have m := (box _).mp ((xy _).mp mx).1
    exact ⟨m.1,m.2.1⟩
  obtain ⟨R,rr⟩ := V.relate U Y (push d (push C (V.env a)))
    (fun z => CodesDigits V (z 2) (z 3) (z 4) (z 1) (z 0)) (by apply dCodesDigits std)
  obtain ⟨p,mp,read⟩ := select rr (by
    intro u mu
    obtain ⟨mapu,w,mw,uw⟩ := (tab _).mp mu
    obtain ⟨wd,ws⟩ := (cap _).mp mw
    obtain ⟨wz,agree⟩ := (cy _).mp wd
    have mapw := (sp _).mp wz
    have hw := (graph_sub mh mapw (join_sub (V:=V) bi (bit_domain_mono da db aw))).mpr agree
    have hu := common_submap mh mapu mapw hw uw bi
    obtain ⟨x,word,cx⟩ := decode_digits std sc bk aw da mapu
    have fx := (code_sub bk ea aw de da df word mh mapu fh cx).mpr hu
    have mx := (box _).mpr ⟨word.1,word.2,fun _ m => map_at word.1 (fx _ (df.1.2 _ m).2)⟩
    obtain ⟨z,dz,cz⟩ := decode_digits std sc bk (fun _ l => l) db mapw
    have xz := (code_sub bk aw (fun _ l => l) da db word dz mapu mapw cx cz).mpr uw
    have mt := (tr _).mpr ⟨⟨a,ma,word⟩,w,z,ws,dz,cz,xz⟩
    exact ⟨x,(xy _).mpr ⟨mx,mt⟩,cx⟩)
  have fy := fin_sub (digit_box_finite std sc ma box) (show V.sub Y X from fun _ m => ((xy _).mp m).1)
  apply (number_le (table_small (finite_bits bk ma da) tab) fy).mp
  exact ⟨p,mp,fun _ _ mu mv eq => (code_unique bk aw da (dx _ (mp.2 _ mu).1) (dx _ (mp.2 _ mv).1)
    ((tab _).mp mu).1 ((tab _).mp mv).1 (read _ mu) (read _ mv)).mp eq⟩

theorem heavy_tree (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (bk : DigitBook V N d C) (db : BitDomain V d V.omega J) (P : Data V J Z b c g μ)
    (pos : IU11121.Positive V.toSets b μ S) (tr : CodedTree V N d C S T) :
    ∃ e f, V.mem e V.omega ∧ DigitWord V N e f ∧ HeavyTree V N e f T := by
  obtain ⟨A,ma,more⟩ := field_more P pos
  obtain ⟨_,U,fin,ctl⟩ := (P.led.1 _).mp ma
  obtain ⟨e,B,me,de,ub⟩ := bit_bound std bk db fin
  have ew := V.omega_ord.1 _ me
  have fb : FiniteSubset V.toSets B J := ⟨bit_domain_mono de db ew,finite_bits bk me de⟩
  obtain ⟨h,D₀,mh,md,cy,rich⟩ := more_cylinder std P pos.1 fb (P.field ma) (mono_controls ctl ub) more
  obtain ⟨f,df,fh⟩ := decode_digits std sc bk ew de mh
  refine ⟨e,f,me,df,coded_tree_closed tr,?_⟩
  intro a X na ea box
  obtain ⟨I,da⟩ := bit_domain std bk.1 (V.omega_ord.1 _ na)
  have fi : FiniteSubset V.toSets I J :=
    ⟨bit_domain_mono da db (V.omega_ord.1 _ na),finite_bits bk na da⟩
  obtain ⟨H,cap⟩ := intersection V.laws D₀ S
  obtain ⟨F,t₁⟩ := tabulate V I D₀
  obtain ⟨G,t₂⟩ := tabulate V I H
  obtain ⟨Y,xy⟩ := intersection V.laws X T
  have cd := mono_controls (raw_controls P.alg.1 fb.1 cy) (bit_domain_mono de da ea)
  have half := half_table P pos.1 fi md cd rich cap t₁ t₂
  have lo := cylinder_code_count std sc bk db P.alg.1 de df mh fh cy na ea da box t₁
  have hi := inside_code_count std sc bk db P.alg.1 de df mh fh cy na ea da box tr cap t₂ xy
  exact ⟨Y,fun _ m => ((xy _).mp m).1,fun _ m => ((xy _).mp m).2,
    lo.trans (half.trans (mul_le_mul_of_nonneg_left hi (two_positive V).le))⟩

end
end IU11121.Spectra.FreshRows
