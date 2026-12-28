import IU11121RowsGapBounds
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
variable {R : V.obj} {side : Bool}

open IU11121 (PosRat RatLT)
variable {z₀ z₁ l₀ r₀ l₁ r₁ l₂ r₂ : V.obj}

theorem GapRun.insert (run : GapRun V I f x y n g)
    (ord : V.Ordinal J) (sub : V.sub I J)
    (mn : V.mem n V.omega) (mf : V.Map f I V.omega) (inj : V.InjOn f I)
    (px : PosRat V.toSets x) (py : PosRat V.toSets y) (xy : RatLT V.toSets x y) (i : V.obj) :
    ∃ a b, RationalGap V x y a b ∧
      ∀ j q r, V.mem j I → V.mem (V.app f j) n → GapValue V f g j q r →
        (V.mem i j → RatLT V.toSets r a) ∧ (V.mem j i → RatLT V.toSets b q) := by
  obtain ⟨d,pd,xd,lo,hi⟩ := run.ceiling (i:=i) ord sub mn mf inj py xy
  obtain ⟨U,h⟩ := V.cut I (push i (push n (V.env f)))
    (fun z => V.mem (z 1) (z 0) ∧ ∃ k, V.atPair (z 3) (z 0) k ∧ V.mem k (z 2))
    (by sets16410)
  have ev (k) : V.mem k U ↔ V.mem k I ∧ V.mem i k ∧ V.mem (V.app f k) n := by
    rw [h]
    exact ⟨fun ⟨kin,ki,_,at',l⟩ => ⟨kin,ki,by rw [map_at mf (show V.atPair f k _ from at')]; exact l⟩,
      fun ⟨kin,ki,l⟩ => ⟨kin,ki,_,(mf.2 _ kin).2,l⟩⟩
  have onum := ord_mem V.omega_ord mn
  have room : ∃ a, PosRat V.toSets a ∧ RatLT V.toSets x a ∧ RatLT V.toSets a d ∧
      ∀ j q r, V.mem j I → V.mem (V.app f j) n → GapValue V f g j q r →
        V.mem i j → RatLT V.toSets r a := by
    by_cases zero : U = V.empty
    · obtain ⟨a,pa,l,t⟩ := rate_between px pd xd
      exact ⟨a,pa,l,t,fun j _ _ mj u _ ij => (nonempty_set ((ev j).mpr ⟨mj,ij,u⟩) zero).elim⟩
    obtain ⟨k,kin,min⟩ := V.laws.foundation U zero
    obtain ⟨ki,ik,kn⟩ := (ev _).mp kin
    obtain ⟨p,w,u,gap,_⟩ := run.value onum mf ki kn
    obtain ⟨pp,pw,xp,pw',_⟩ := gap
    obtain ⟨a,pa,l,t⟩ := rate_between pw pd (lo _ _ _ ki kn u ik)
    refine ⟨a,pa,rate_trans px pw pa (rate_trans px pp pw xp pw') l,t,?_⟩
    intro j q r mj m v ij
    rcases ord.2.2 _ _ (sub _ mj) (sub _ ki) with e|e|e
    · subst j
      obtain ⟨rfl,rfl⟩ := v.unique u
      exact l
    · exact (min _ e ((ev _).mpr ⟨mj,ij,m⟩)).elim
    obtain ⟨_,_,v',gap',_⟩ := run.value onum mf mj m
    obtain ⟨rfl,rfl⟩ := v.unique v'
    exact rate_trans gap'.2.1 pp pa (run.separate onum mf inj ki mj kn m u v e)
      (rate_trans pp pw pa pw' l)
  obtain ⟨a,pa,xa,ad,gt⟩ := room
  obtain ⟨b,pb,ab,bd⟩ := rate_between pa pd ad
  obtain ⟨by',lt⟩ := hi b pb bd
  exact ⟨a,b,⟨pa,pb,xa,ab,by'⟩,fun _ _ _ mj l v => ⟨gt _ _ _ mj l v,lt _ _ _ mj l v⟩⟩

end
end IU11121.Spectra.FreshRows
