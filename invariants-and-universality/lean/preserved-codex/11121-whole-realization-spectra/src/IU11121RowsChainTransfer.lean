import IU11121RowsStripNull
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


def SmallUnion (V : ZFCModel.{0}) (J f a : V.obj) :=
  ∀ z, V.mem z a ↔ ∃ j, V.mem j J ∧ V.mem z (V.app f j)

theorem null_down (pr : Probability V.toSets p d ρ) (ma : V.mem a d)
    (mt : V.mem t d) (sub : V.sub t a) (za : V.app ρ a = V.empty) :
    V.app ρ t = V.empty := by
  have h := IU11122.measure_mono pr mt ma sub
  rw [za] at h
  exact sub_eq (V:=V) h (fun _ m => (V.laws.empty_spec _ m).elim)

theorem null_cup (pr : Probability V.toSets p d ρ) (sm : V.AtMost J V.omega)
    (mf : V.Map f J d) (zero : ∀ j, V.mem j J → V.app ρ (V.app f j) = V.empty) :
    ∃ t, V.mem t d ∧ SmallUnion V J f t ∧ V.app ρ t = V.empty := by
  by_cases ne : ∃ j, V.mem j J
  case neg =>
    exact ⟨_,sigma_empty pr.1,fun _ => iff_of_false (V.laws.empty_spec _) (fun ⟨j,m,_⟩ =>
      ne ⟨j,m⟩),pr.2.2.2.1⟩
  obtain ⟨h,mh,oh⟩ := onto_of_small sm ne
  obtain ⟨g,mg,ev⟩ := IU11122.compose_internal mh mf
  obtain ⟨t,mt,un,zt⟩ := IU11122.null_patch_union pr mg
    fun n mn => by rw [ev n mn];exact zero _ (mh.2 _ mn).1
  refine ⟨t,mt,fun z => (un _).trans ?_,zt⟩
  constructor
  · rintro ⟨n,mn,m⟩
    rw [ev _ mn] at m
    exact ⟨_,(mh.2 _ mn).1,m⟩
  rintro ⟨j,mj,m⟩
  obtain ⟨n,mn,rfl⟩ := oh _ mj
  exact ⟨_,mn,by rw [ev _ mn];exact m⟩

theorem chain_transfer (pr : Probability V.toSets p d ρ) (pn : Probability V.toSets p d ν)
    (sm : V.AtMost J V.omega) (mf : V.Map f J d) (mg : V.Map g J d)
    (ma : V.mem a d) (_mt : V.mem t d) (eq : V.app ρ a = V.app ν t)
    (mass : ∀ j, V.mem j J → V.app ρ (V.app f j) = V.app ν (V.app g j))
    (le : ∀ j, V.mem j J → V.app ρ (omitE V (V.app f j) a) = V.empty)
    (chain : ∀ j k, V.mem j J → V.mem k J →
      V.sub (V.app g j) (V.app g k) ∨ V.sub (V.app g k) (V.app g j))
    (cover : SmallUnion V J g t) :
    ∃ s, V.mem s d ∧ V.app ρ s = V.empty ∧
      ∀ z, ¬ V.mem z s → (V.mem z a ↔ ∃ j, V.mem j J ∧ V.mem z (V.app f j)) := by
  have al := sigma_field pr.1
  obtain ⟨r,hr⟩ := V.relate J d (push a (V.env f))
    (fun s => ∃ u, V.atPair (s 3) (s 0) u ∧ Diff V.toSets u (s 2) (s 1))
    (by unfold Diff;sets16410)
  obtain ⟨h,mh,rh⟩ := select hr fun _ m =>
    ⟨_,inO al (mf.2 _ m).1 ma,_,(mf.2 _ m).2,onO _ _ _⟩
  have along (j) (mj : V.mem j J) : V.app h j = omitE V (V.app f j) a := by
    obtain ⟨u,k,hu⟩ := rh _ mj
    change V.atPair f j u at k
    rw [map_at mf k]
    exact V.laws.ext _ _ fun x => (hu x).trans (onO _ _ _ x).symm
  obtain ⟨s,ms,us,zs⟩ := null_cup pr sm mh fun j mj => by rw [along _ mj];exact le _ mj
  obtain ⟨v,mv,uv⟩ := small_cup pr.1 sm mf
  have m := inM al ma mv
  have sub : V.sub (meetE V a v) a := fun _ k => ((onM _ _ _ _).mp k).1
  have same : V.app ρ (meetE V a v) = V.app ρ a := by
    apply sub_eq (V:=V) (IU11122.measure_mono pr m ma sub)
    intro q hit
    rw [eq] at hit
    have ne : ∃ j, V.mem j J := by
      by_contra no
      have emp := V.laws.ext t V.empty fun z =>
        (cover z).trans (iff_of_false (fun ⟨j,mj,_⟩ => no ⟨j,mj⟩) (V.laws.empty_spec z))
      rw [emp,pn.2.2.2.1] at hit
      exact V.laws.empty_spec _ hit
    obtain ⟨k,mk,ok⟩ := onto_of_small sm ne
    obtain ⟨b,mb,rb⟩ := IU11122.compose_internal mk mg
    have ch (n l) (mn : V.mem n V.omega) (ml : V.mem l V.omega) :
        V.sub (V.app b n) (V.app b l) ∨ V.sub (V.app b l) (V.app b n) := by
      rw [rb _ mn,rb _ ml]
      exact chain _ _ (mk.2 _ mn).1 (mk.2 _ ml).1
    have un : UnionSeq V.toSets b t := by
      intro z
      rw [cover]
      constructor
      · rintro ⟨j,mj,kz⟩
        obtain ⟨n,mn,rfl⟩ := ok _ mj
        exact ⟨n,mn,by rw [rb _ mn];exact kz⟩
      rintro ⟨n,mn,kz⟩
      rw [rb _ mn] at kz
      exact ⟨_,(mk.2 _ mn).1,kz⟩
    obtain ⟨n,mn,read⟩ := chain_read pn mb ch un hit
    have mj := (mk.2 _ mn).1
    rw [rb _ mn,← mass _ mj] at read
    refine IU11122.measure_le_off_patch pr (mf.2 _ mj).1 m ms zs ?_ _ read
    intro z _ off hz
    refine (onM _ _ _ _).mpr ⟨?_,(uv _).mpr ⟨_,mj,hz⟩⟩
    by_contra out
    exact off ((us _).mpr ⟨_,mj,by rw [along _ mj,onO];exact ⟨hz,out⟩⟩)
  have z' := quiet_step pr m ma sub same (show Diff V.toSets a (meetE V a v)
    (omitE V a v) from fun z => by rw [onO,onM];tauto)
  have m' := inO al ma mv
  refine ⟨_,inJ al ms m',IU11122.null_patch_step pr ms m' (inJ al ms m') (onJ _ _ _) zs z',?_⟩
  intro z out
  constructor
  · intro za
    apply (uv _).mp
    by_contra no
    exact out ((onJ _ _ _ _).mpr (.inr ((onO _ _ _ _).mpr ⟨za,no⟩)))
  rintro ⟨j,mj,hz⟩
  by_contra no
  exact out ((onJ _ _ _ _).mpr (.inl ((us _).mpr ⟨_,mj,by rw [along _ mj,onO];exact ⟨hz,no⟩⟩)))

end
end IU11121.Spectra.FreshRows
