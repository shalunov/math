import IU11121RowsCylinders
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


def AgreesOff (V : ZFCModel.{0}) (i a q : V.obj) :=
  ∀ x y z, V.mem x i → V.mem y i → V.mem z i → ¬ V.atPair a x y → ¬ V.atPair a x z →
    (V.mem q y ↔ V.mem q z)

theorem digit_support (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (ex : Extreme V.toSets d (Graph V.toSets i b i p d μ F) ν) (q : V.obj) :
    ∃ a, V.mem a d ∧ V.app ν a = V.empty ∧ AgreesOff V i a q := by
  have sig := bi.2.1
  have al := sigma_field prod.2.1
  obtain ⟨e,se,be,ed⟩ := base_field sig prod
  obtain ⟨w,mw,rw⟩ := complement_query bi q
  obtain ⟨a,ca⟩ := V.cartesian i w
  have ma := prod.2.2.1 a ⟨i,w,sig.2.1,mw,ca⟩
  have mt := inO al al.2.1 ma
  obtain ⟨u,mu,za,zt⟩ := extreme_separator ex se be ed ma mt fun _ l h => ((onO _ _ _ _).mp h).2 l
  obtain ⟨s,_,cs⟩ := (be _).mp mu
  have ma' := inM al (inO al al.2.1 (ed _ mu)) ma
  have mt' := inM al (ed _ mu) mt
  let h := joinE V (meetE V (omitE V p u) a) (meetE V u (omitE V p a))
  have good (x y) (mx : V.mem x i) (my : V.mem y i) (no : ¬ V.atPair h x y) :
      V.mem q y ↔ ¬ V.mem x s := by
    change ¬ V.mem (V.ordered x y) h at no
    unfold h at no
    simp only [onJ,onM,onO,prod_mem ca,prod_mem cs,prod_mem prod.1,rw y] at no
    tauto
  exact ⟨_,inJ al ma' mt',IU11122.null_patch_step ex.1.1 ma' mt' (inJ al ma' mt') (onJ _ _ _) za zt,
    fun x y z mx my mz ny nz => (good x y mx my ny).trans (good x z mx mz nz).symm⟩

def ThinEvent (V : ZFCModel.{0}) (i a : V.obj) :=
  ∀ x y z, V.mem x i → V.mem y i → V.mem z i → V.atPair a x y → V.atPair a x z → y = z

theorem extreme_thin (bi : BorelI V.toSets i b) (prod : Product V.toSets i b i b p d)
    (ex : Extreme V.toSets d (Graph V.toSets i b i p d μ F) ν) :
    ∃ a, V.mem a d ∧ V.app ν a = V.empty ∧ ThinEvent V i (omitE V p a) := by
  obtain ⟨Q,f,rq,mf,onto⟩ := IU11122.ratio_codes V
  obtain ⟨r,hr⟩ := V.relate V.omega d (push f (push ν (push V.empty (V.env i))))
    (fun s => ∃ q, V.atPair (s 2) (s 0) q ∧ V.atPair (s 3) (s 1) (s 4) ∧
      AgreesOff V (s 5) (s 1) q) (by unfold AgreesOff;int16410)
  have mν := (probability_charge ex.1.1).1
  obtain ⟨g,mg,ev⟩ := select hr (by
    intro n mn
    obtain ⟨a,ma,zero,good⟩ := digit_support bi prod ex (V.app f n)
    have p := (mν.2 _ ma).2
    rw [zero] at p
    exact ⟨_,ma,_,(mf.2 _ mn).2,p,good⟩)
  have get (n) (mn : V.mem n V.omega) : V.app ν (V.app g n) = V.empty ∧
      AgreesOff V i (V.app g n) (V.app f n) := by
    obtain ⟨q,fq,zero,h⟩ := ev _ mn
    change V.atPair f n q at fq
    rw [map_at mf fq]
    exact ⟨map_at mν zero,h⟩
  obtain ⟨a,ma,un,zero⟩ := IU11122.null_patch_union ex.1.1 mg fun _ m => (get _ m).1
  refine ⟨_,ma,zero,?_⟩
  intro x y z mx my mz xy xz
  apply V.laws.ext
  intro q
  by_cases mq : V.mem q Q
  · obtain ⟨n,mn,rfl⟩ := onto q mq
    exact (get n mn).2 _ _ _ mx my mz
      (fun h => ((onO _ _ _ _).mp xy).2 ((un _).mpr ⟨_,mn,h⟩))
      (fun h => ((onO _ _ _ _).mp xz).2 ((un _).mpr ⟨_,mn,h⟩))
  exact iff_of_false (fun m => mq ((rq _).mpr (((interval_cut bi.1 my).2.1 _ m).1)))
    (fun m => mq ((rq _).mpr (((interval_cut bi.1 mz).2.1 _ m).1)))

end
end IU11121.Spectra.FreshRows
