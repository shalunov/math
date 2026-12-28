import IU11121RowsPeak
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


def Adheres (V : ZFCModel.{0}) (b μ f h r : V.obj) :=
  ∀ a, V.mem a b → V.sub a r → (∀ x, V.mem x a → V.app h x ≠ V.app f x) → V.app μ a = V.empty

def Part (V : ZFCModel.{0}) (i b μ y c f h r : V.obj) :=
  Meas V.toSets i b y c h ∧ Adheres V b μ f h r

def PartRaw (V : ZFCModel.{0}) (i b μ y c f h r o : V.obj) :=
  V.Map h i y ∧ (∀ a, V.mem a c → ∃ s, V.mem s b ∧ Pull V i h a s) ∧
  ∀ a, V.mem a b → V.sub a r →
    (∀ x u, V.mem x a → V.atPair h x u → ¬ V.atPair f x u) → V.atPair μ a o

theorem dPartRaw (V : ZFCModel.{0}) (i b μ y c f h r o : Nat) :
    V.D (fun s => PartRaw V (s i) (s b) (s μ) (s y) (s c) (s f) (s h) (s r) (s o)) := by
  unfold PartRaw
  apply D.both (D.graph V h i y)
  unfold Pull
  int16410

theorem part_iff (pr : Probability V.toSets i b μ) (mf : V.Map f i y) :
    PartRaw V i b μ y c f h r V.empty ↔ Part V i b μ y c f h r := by
  obtain ⟨_,mm⟩ := pr.2.1
  unfold PartRaw Part Meas
  rw [and_assoc]
  refine and_congr_right fun mh => and_congr ?_ ?_
  · exact forall_congr' fun _ => imp_congr_right fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (pull_iff mh)
  refine forall_congr' fun a => imp_congr_right fun ma => imp_congr_right fun _ =>
    imp_congr ?_ ⟨fun m => map_at mm m,fun eq => eq ▸ (mm.2 _ ma).2⟩
  constructor
  · intro no x mx eq
    have xi := event_subset pr.1 ma _ mx
    exact no x _ mx (mh.2 _ xi).2 (eq.symm ▸ (mf.2 _ xi).2)
  intro no x u mx h f
  exact no _ mx ((map_at mh h).trans (map_at mf f).symm)

theorem adherent_piece (p : Probability V.toSets i b μ) (mf : V.Map f i y)
    (localA : LocalAgreement V i b μ y c)
    (mr : V.mem r b) (pos : V.app μ r ≠ V.empty) :
    ∃ h e, Part V i b μ y c f h e ∧ V.mem e b ∧ V.sub e r ∧ V.app μ e ≠ V.empty := by
  obtain ⟨h,mh,hit⟩ := localA f mf _ mr pos
  obtain ⟨E,hE⟩ := equality_set mf mh.1
  obtain ⟨D,hd⟩ := V.cut b (push r (V.env E)) (fun s =>
    V.sub (s 0) (s 1) ∧ Disjoint V.toSets (s 0) (s 2)) (by unfold Disjoint; int16410)
  change ∀ t, V.mem t D ↔ V.mem t b ∧ V.sub t r ∧ Disjoint V.toSets t E at hd
  have cl : UnionClosed V b D := by
    have sub : V.sub D b := fun _ m => ((hd _).mp m).1
    refine ⟨sub,(hd _).mpr ⟨sigma_empty p.1,fun _ m => (V.laws.empty_spec _ m).elim,
      fun _ m => (V.laws.empty_spec _ m).elim⟩,?_⟩
    intro g t mg un
    refine (hd _).mpr ⟨p.1.2.2.2 _ _ (codomain mg sub) un,?_,?_⟩
    · intro x m
      obtain ⟨n,mn,hit⟩ := (un _).mp m
      exact ((hd _).mp (mg.2 _ mn).1).2.1 _ hit
    intro x m
    obtain ⟨n,mn,k⟩ := (un _).mp m
    exact ((hd _).mp (mg.2 _ mn).1).2.2 _ k
  obtain ⟨t,mt,top⟩ := maximal_event p cl
  obtain ⟨_,tr,dis⟩ := (hd _).mp mt
  obtain ⟨e,de⟩ := difference V.laws r t
  have me := p.1.2.2.1 _ _ _ mr (cl.1 _ mt) de
  have sub : V.sub e r := fun _ m => ((de _).mp m).1
  refine ⟨h,e,⟨mh,?_⟩,me,sub,?_⟩
  · intro a ma ae no
    exact maximal_off p cl mt top ((hd _).mpr ⟨ma,fun _ m => sub _ (ae _ m),
      fun x m u => no _ m ((hE _).mp u).2.symm⟩) fun _ m => ((de _).mp (ae _ m)).2
  intro zero
  obtain ⟨x,mx,no,eq⟩ := hit _ me zero
  exact no ((de _).mpr ⟨mx,fun m =>
    dis _ m ((hE _).mpr ⟨event_subset p.1 mr _ mx,eq.symm⟩)⟩)

end
end IU11121.Spectra.FreshRows
