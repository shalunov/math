import IU13BGmSepPull

/-! Uniform internal countable covers. At stage n every point belongs
to some cell indexed in one fixed countable set. -/
namespace IU13B.ModelBT.Wadge.Sep
open IU16410 IU16410.ZFCModel IU13B.ModelBT.Line.Lz
universe u
variable {M : ZFCModel.{u}}
variable {X P Y J Z A B C D R S T U V W F G K b t x y f i n m q : M.obj}

def index (M : ZFCModel.{u}) (R n j z : M.obj) :=
  ∃ q, q = M.ordered n j ∧ M.atPair R q z

def cell (M : ZFCModel.{u}) (X R n j U : M.obj) :=
  ∀ z, M.mem z U ↔ M.mem z X ∧ index M R n j z

def row (M : ZFCModel.{u}) (X J R n C : M.obj) :=
  ∀ U, M.mem U C ↔ ∃ j, M.mem j J ∧ cell M X R n j U

theorem cell_set (X R n j : M.obj) : ∃ U, cell M X R n j U :=
  M.cut X (push R (push n (M.env j)))
    (fun s => index M (s 1) (s 2) (s 3) (s 0)) (by unfold index; int16410)

theorem row_set (k : M.AtMost J M.omega) (X R n : M.obj) :
    ∃ C, M.AtMost C M.omega ∧ row M X J R n C := by
  obtain ⟨T,r⟩ := M.relate J (M.power X) (push X (push R (M.env n)))
    (fun s => cell M (s 2) (s 3) (s 4) (s 0) (s 1)) (by unfold cell index; int16410)
  change M.Rel J (M.power X) T (cell M X R n) at r
  obtain ⟨C,c,l⟩ := small_image r k (fun _ _ _ _ _ _ u v =>
    M.laws.ext _ _ fun z => (u z).trans (v z).symm)
  refine ⟨C,c,fun U => ⟨fun m => ((l _).mp m).2,?_⟩⟩
  rintro ⟨j,hj,b⟩
  exact (l _).mpr ⟨(M.laws.power_spec _ _).mpr (fun _ e => ((b _).mp e).1),j,hj,b⟩

theorem row_unique {C' : M.obj} (h : row M X J R n C) (l : row M X J R n C') :
    C = C' := M.laws.ext _ _ fun U => (h U).trans (l U).symm

theorem row_small (k : M.AtMost J M.omega) (h : row M X J R n C) :
    M.mem C (M.power (M.power X)) ∧ M.AtMost C M.omega := by
  obtain ⟨C',c,g⟩ := row_set k X R n
  have l := row_unique h g
  refine ⟨(M.laws.power_spec _ _).mpr ?_,l.symm ▸ c⟩
  intro U u
  obtain ⟨_,_,v⟩ := (h U).mp u
  exact (M.laws.power_spec _ _).mpr (fun _ m => ((v _).mp m).1)

theorem requirements (k : M.AtMost J M.omega)
    (tot : ∀ n, M.mem n M.omega → ∀ z, M.mem z X → ∃ j, M.mem j J ∧ index M R n j z) :
    ∃ K, Book M M.omega X K ∧
      ∀ F, Hits M K F → ∀ n, M.mem n M.omega →
        ∃ D j, M.mem D F ∧ M.mem j J ∧ ∀ z, M.mem z D → index M R n j z := by
  obtain ⟨T,r⟩ := M.relate M.omega (M.power (M.power X)) (push X (push J (M.env R)))
    (fun s => row M (s 2) (s 3) (s 4) (s 0) (s 1))
    (by unfold row cell index; int16410)
  change M.Rel M.omega (M.power (M.power X)) T (row M X J R) at r
  obtain ⟨K,l,g⟩ := small_image r (M.refl_bound _) (fun _ _ _ _ _ _ => row_unique)
  refine ⟨K,⟨l,?_⟩,?_⟩
  · intro C hc
    obtain ⟨m,n,hn,h⟩ := (g _).mp hc
    refine ⟨(row_small k h).2,fun U u =>
      (M.laws.power_spec _ _).mp ((M.laws.power_spec _ _).mp m U u),?_⟩
    intro z hz
    obtain ⟨j,hj,a⟩ := tot n hn z hz
    obtain ⟨U,u⟩ := cell_set X R n j
    exact ⟨U,(h _).mpr ⟨j,hj,u⟩,(u _).mpr ⟨hz,a⟩⟩
  · intro F hit n hn
    obtain ⟨C,_,h⟩ := row_set k X R n
    obtain ⟨D,U,d,u,s⟩ := hit C ((g _).mpr ⟨(row_small k h).1,n,hn,h⟩)
    obtain ⟨j,hj,v⟩ := (h _).mp u
    exact ⟨D,j,d,hj,fun _ e => ((v _).mp (s _ e)).2⟩

end IU13B.ModelBT.Wadge.Sep
