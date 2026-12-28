import IU11121RowsGapOrder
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

theorem GapRun.separate (run : GapRun V I f x y n g)
    (onum : V.Ordinal n) (mf : V.Map f I V.omega) (inj : V.InjOn f I)
    (mi : V.mem i I) (mj : V.mem j I) (u : V.mem (V.app f i) n) (v : V.mem (V.app f j) n)
    (a₀ : GapValue V f g i a b) (a₁ : GapValue V f g j q r) (ij : V.mem i j) :
    RatLT V.toSets r a := by
  rcases onum.2.2 _ _ u v with e|l|l
  · obtain rfl := inj _ _ mi mj e
    exact (not_self V _ ij).elim
  · obtain ⟨_,_,t,_,ok⟩ := run.value onum mf mj v
    obtain ⟨rfl,rfl⟩ := a₁.unique t
    exact (ok _ _ _ mi l a₀).2 ij
  obtain ⟨_,_,t,_,ok⟩ := run.value onum mf mi u
  obtain ⟨rfl,rfl⟩ := a₀.unique t
  exact (ok _ _ _ mj l a₁).1 ij

theorem GapRun.ceiling (run : GapRun V I f x y n g)
    (ord : V.Ordinal J) (sub : V.sub I J)
    (mn : V.mem n V.omega) (mf : V.Map f I V.omega) (inj : V.InjOn f I)
    (py : PosRat V.toSets y) (xy : RatLT V.toSets x y) :
    ∃ d, PosRat V.toSets d ∧ RatLT V.toSets x d ∧
      (∀ j q r, V.mem j I → V.mem (V.app f j) n → GapValue V f g j q r →
        V.mem i j → RatLT V.toSets r d) ∧
      ∀ b, PosRat V.toSets b → RatLT V.toSets b d → RatLT V.toSets b y ∧
        ∀ j q r, V.mem j I → V.mem (V.app f j) n → GapValue V f g j q r →
          V.mem j i → RatLT V.toSets b q := by
  obtain ⟨U,h⟩ := V.cut I (push i (push n (V.env f)))
    (fun z => V.mem (z 0) (z 1) ∧ ∃ k, V.atPair (z 3) (z 0) k ∧ V.mem k (z 2))
    (by sets16410)
  have ev (k) : V.mem k U ↔ V.mem k I ∧ V.mem k i ∧ V.mem (V.app f k) n := by
    rw [h]
    exact ⟨fun ⟨kin,ki,_,at',l⟩ => ⟨kin,ki,by rw [map_at mf (show V.atPair f k _ from at')]; exact l⟩,
      fun ⟨kin,ki,l⟩ => ⟨kin,ki,_,(mf.2 _ kin).2,l⟩⟩
  have ui : V.sub U I := fun _ m => ((ev _).mp m).1
  obtain ⟨t,mt,eq⟩ := restrict_map mf ui
  have fin : FiniteSet V U := finite_of_bound
    ⟨t,⟨mt.1,fun _ m => ⟨by rw [eq _ m];exact ((ev _).mp m).2.2,(mt.2 _ m).2⟩⟩,
      fun _ _ m l e => inj _ _ (ui _ m) (ui _ l) ((eq _ m).symm.trans (e.trans (eq _ l)))⟩ (finite_num V mn)
  have onum := ord_mem V.omega_ord mn
  rcases finite_last ord (join_sub (V:=V) ui sub) fin with e|⟨k,kin,last⟩
  · refine ⟨y,py,xy,?_,fun b _ bd => ⟨bd,?_⟩⟩
    · intro j q r mj l u _
      obtain ⟨_,_,v,gap,_⟩ := run.value onum mf mj l
      obtain ⟨rfl,rfl⟩ := u.unique v
      exact gap.2.2.2.2
    intro j _ _ mj l _ ji
    exact (nonempty_set ((ev _).mpr ⟨mj,ji,l⟩) e).elim
  obtain ⟨ki,klt,kn⟩ := (ev _).mp kin
  obtain ⟨a,w,u,gap,_⟩ := run.value onum mf ki kn
  obtain ⟨pa,pw,xa,aw,wy⟩ := gap
  refine ⟨a,pa,xa,?_,?_⟩
  · intro j q r mj l v ij
    exact run.separate onum mf inj ki mj kn l u v ((ord_mem ord (sub _ mj)).1 _ ij _ klt)
  intro b pb ba
  have bw := rate_trans pb pa pw ba aw
  refine ⟨rate_trans pb pw py bw wy,?_⟩
  intro j q r mj l v ji
  rcases last _ ((ev _).mpr ⟨mj,ji,l⟩) with jk|e
  · obtain ⟨_,_,w',gap',_⟩ := run.value onum mf mj l
    obtain ⟨rfl,rfl⟩ := v.unique w'
    exact rate_trans pb pw gap'.1 bw (run.separate onum mf inj mj ki l kn v u jk)
  subst j
  obtain ⟨rfl,rfl⟩ := v.unique u
  exact ba

end
end IU11121.Spectra.FreshRows
