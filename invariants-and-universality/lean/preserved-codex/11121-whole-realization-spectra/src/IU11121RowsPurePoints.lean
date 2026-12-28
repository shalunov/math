import IU11121RowsEventBound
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


def PositiveAtomAt (V : ZFCModel.{0}) (y Q a x : V.obj) :=
  ∃ z, V.mem z y ∧ V.atPair a x z ∧ V.app (V.app Q x) (V.singleton z) ≠ V.empty

theorem positive_atom_points (law : Law V i b μ p d ρ) (std : Standard V.toSets i b y c)
    (out : Product V.toSets i b y c w e) (ker : Kernel V.toSets i b y c Q)
    (pure' : AE V.toSets i b μ (fun x => Pure V.toSets y (V.app Q x)))
    (ma : V.mem a e) (high : ¬ AE V.toSets i b μ (VerticalNull V.toSets y Q a)) :
    ∃ S, V.mem S b ∧ V.app μ S ≠ V.empty ∧ ∀ x, V.mem x S → PositiveAtomAt V y Q a x := by
  obtain ⟨r,mr,zr,full⟩ := pure'
  have pr := law.1.2.1
  obtain ⟨t,sam⟩ := kernel_sampler law.1 law.2.1 std ker
  obtain ⟨v,g,h,mv,mg,_,_,sections',eq,_⟩ := sampler_events pr.1 std.2.1 out sam ma
  obtain ⟨s,ms,ev⟩ := positive_sections law mv
  have pos : V.app μ s ≠ V.empty := by
    intro zero
    apply high
    exact (eq μ).mpr ⟨_,ms,zero,fun x mx miss => Classical.byContradiction fun no =>
      miss ((ev _).mpr ⟨mx,no⟩)⟩
  obtain ⟨S,dif⟩ := difference V.laws s r
  have mS := pr.1.2.2.1 _ _ _ ms mr dif
  refine ⟨_,mS,fun z => pos (split_null V.laws pr ms mr zr
    (fun u _ du => (show S = u from V.laws.ext _ _ fun l =>
      (dif l).trans (du l).symm) ▸ z)),?_⟩
  intro x hx
  obtain ⟨sx,outside⟩ := (dif _).mp hx
  obtain ⟨mx,non⟩ := (ev _).mp sx
  obtain ⟨gs,hs,read⟩ := sections' _ mx
  obtain ⟨z,mz,zpos⟩ := atom_in_event law.1.1 std (ker.2.1 _ mx) (full _ mx outside)
    (mg.2 _ mx).1 (fun z => non ⟨_,hs,read.trans z⟩)
  exact ⟨z,((gs _).mp mz).1,((gs _).mp mz).2,zpos⟩

theorem pure_points (law : Law V i b μ p d ρ) (std : Standard V.toSets i b y c)
    (out : Product V.toSets i b y c w e) (ker : Kernel V.toSets i b y c Q)
    (joint : KernelJoint V i b μ y w e Q ν)
    (pure' : AE V.toSets i b μ (fun x => Pure V.toSets y (V.app Q x))) :
    ∃ A h, (∀ a, V.mem a A ↔ V.mem a e ∧ V.app ν a ≠ V.empty) ∧
      V.Map h A i ∧ V.InjOn h A ∧ ∀ a, V.mem a A → PositiveAtomAt V y Q a (V.app h a) := by
  obtain ⟨k,card,sz,large⟩ := event_cardinal law std out
  obtain ⟨_,mν⟩ := joint.1.2.1
  obtain ⟨A,hA⟩ := V.cut e (push ν (V.env V.empty))
    (fun z => ¬ V.atPair (z 1) (z 0) (z 2)) (by sets16410)
  have read (a) : V.mem a A ↔ V.mem a e ∧ V.app ν a ≠ V.empty := by
    refine (hA _).trans (and_congr_right fun ma => ?_)
    exact not_congr ⟨fun h => map_at mν h,fun h => h ▸ (mν.2 _ ma).2⟩
  obtain ⟨L,hL⟩ := V.relate A i (push y (push Q (V.env V.empty)))
    (fun s => ∃ z, V.mem z (s 2) ∧ V.atPair (s 0) (s 1) z ∧ ChoiceAtom V (s 3) (s 1) z (s 4))
    (by unfold ChoiceAtom;sets16410)
  have ok (a x) (ma : V.mem a A) (mx : V.mem x i) :
      V.atPair L a x ↔ PositiveAtomAt V y Q a x := by
    refine (hL.2 _ _ ma mx).trans (exists_congr fun z => and_congr_right fun mz => ?_)
    exact and_congr Iff.rfl (choice_atom_iff law.1.1 std ker mx mz)
  have sub : V.sub A e := fun _ m => ((read _).mp m).1
  obtain ⟨h,mh,inj,ev⟩ := distinct_choices (L := L) (i := i) card
    (ZFCModel.trans (sub_bound sub) sz) (by
      intro a ma
      obtain ⟨me,pos⟩ := (read _).mp ma
      obtain ⟨S,ms,sp,all⟩ := positive_atom_points law std out ker pure' me
        (fun h => pos ((joint.2.2 _ me).mpr h))
      have si := field_sub (sigma_field law.1.2.1.1) ms
      exact ⟨S,si,large _ ms sp,fun x mx => (ok _ _ ma (si _ mx)).mpr (all x mx)⟩)
  exact ⟨_,_,read,mh,inj,fun a ma => (ok _ _ ma (mh.2 _ ma).1).mp (ev a ma)⟩

end
end IU11121.Spectra.FreshRows
