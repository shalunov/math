import IU11121RowsMatch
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


def Pattern (V : ZFCModel.{0}) (o ω x s h e Z H : V.obj) :=
  ∃ u y, V.sub u s ∧ (∃ n, V.mem n ω ∧ V.Equinum u n) ∧ Controls V x e u ∧
    V.mem y e ∧ (∀ m, V.mem m Z ↔ ∃ i, V.mem i u ∧ V.atPair h i m) ∧
      ∀ i m, V.mem i u → V.atPair h i m → (V.mem m H ↔ V.atPair y i o)

theorem pattern_table (pr : V.Product L L K) (x s h e : V.obj) :
    ∃ D, V.mem D (V.power K) ∧ ∀ Z H, V.mem Z L → V.mem H L →
      (V.atPair D Z H ↔ Pattern V V.one V.omega x s h e Z H) := by
  obtain ⟨D,hD⟩ := V.cut K (push V.one (push V.omega (push x (push s (push h (V.env e))))))
    (fun a => ∃ Z H, a 0 = V.ordered Z H ∧ Pattern V (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) Z H)
    (by unfold Pattern Controls; sets16410)
  refine ⟨D,(V.laws.power_spec _ _).mpr (fun _ m => ((hD _).mp m).1),?_⟩
  intro Z H mZ mH
  constructor
  · intro h
    obtain ⟨_,Z',H',eq,t⟩ := (hD _).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact t
  exact fun p => (hD _).mpr ⟨(pr _).mpr ⟨_,_,mZ,mH,rfl⟩,_,_,rfl,p⟩

theorem make_pattern (li : Lists V L) (mh : V.Map h s V.omega) (ih : V.InjOn h s)
    (fu : FiniteSubset V.toSets u s) (ctr : Controls V x e u) (my : V.mem y e) :
    ∃ Z H, V.mem Z L ∧ V.mem H L ∧ Pattern V V.one V.omega x s h e Z H ∧
      (∀ m, V.mem m Z → ∃ i, V.mem i u ∧ V.app h i = m) ∧
      ∀ i, V.mem i u → (V.mem (V.app h i) H ↔ V.atPair y i V.one) := by
  obtain ⟨Z,eZ,z⟩ := bij_image (V := V) mh ih fu.1
  have fZ := finite_of_bound (V := V) (sym_bound eZ) fu.2
  have sZ : V.sub Z V.omega := by
    intro m mm
    obtain ⟨i,mi,rfl⟩ := (z _).mp mm
    exact (mh.2 _ (fu.1 _ mi)).1
  obtain ⟨H,hH⟩ := V.cut Z (push h (push u (push y (V.env V.one))))
    (fun a => ∃ i, V.mem i (a 2) ∧ V.atPair (a 1) i (a 0) ∧ V.atPair (a 3) i (a 4))
    (by sets16410)
  have sH : V.sub H Z := fun _ m => ((hH _).mp m).1
  have val (i) (mi : V.mem i u) : V.mem (V.app h i) H ↔ V.atPair y i V.one := by
    rw [hH]
    constructor
    · rintro ⟨_,j,mj,he,hy⟩
      exact ih _ _ (fu.1 _ mj) (fu.1 _ mi) (map_at mh he) ▸ hy
    exact fun hy => ⟨(z _).mpr ⟨_,mi,rfl⟩,i,mi,(mh.2 _ (fu.1 _ mi)).2,hy⟩
  refine ⟨Z,H,(li _).mpr ⟨sZ,fZ⟩,(li _).mpr ⟨fun _ m => sZ _ (sH _ m),fin_sub fZ sH⟩,
    ⟨u,y,fu.1,fu.2,ctr,my,?_,?_⟩,fun m => (z m).mp,val⟩
  · intro m
    rw [z]
    exact ⟨fun ⟨i,mi,eq⟩ => ⟨i,mi,eq ▸ (mh.2 _ (fu.1 _ mi)).2⟩,
      fun ⟨i,mi,he⟩ => ⟨i,mi,map_at mh he⟩⟩
  intro i m mi he
  rw [← map_at mh he,val _ mi]

end
end IU11121.Spectra.FreshRows
