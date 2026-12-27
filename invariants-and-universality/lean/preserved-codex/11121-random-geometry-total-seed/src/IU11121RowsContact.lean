import IU11121RowsWindows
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


theorem window_contact {H : W'.obj}
    (book : Catalog V Q L J D f F)
    (ex : Excluded W' (R'.old F) (R'.old f) (R'.old u) G₂ H)
    (fixed : u ≠ V.empty → ∀ x y, W'.atPair G₂ x y → Matches R R' Q x₁ x)
    (miss : ∀ j, V.mem j V.omega → W'.mem (R'.old j) H →
       ¬ Window W (R.old F) (R.old f) (R.old u) (R.old j) x₁ y₁) :
    Contact R R' f G₂ x₁ y₁ := by
  obtain ⟨list,pair,prod,mf,_,mF,oF⟩ := book
  intro d md
  have m := (lift_map R mf).1
  rw [lift_omega] at m
  obtain ⟨s,ms,px⟩ := probe_exists (list.lift R) m ((old_nat R _).mpr md) x₁
  obtain ⟨t,mt,py⟩ := probe_exists (list.lift R) m ((old_nat R _).mpr md) y₁
  obtain ⟨a,ma,rfl⟩ := (R.membership _ _).mp ms
  obtain ⟨b,mb,rfl⟩ := (R.membership _ _).mp mt
  obtain ⟨j,mj,row⟩ := oF _ ((prod_mem prod).mpr ⟨md,(prod_mem pair).mpr ⟨ma,mb⟩⟩)
  by_contra lack
  apply miss j mj _ ((window_lift R mF row mj).mpr ⟨fun _ => px,py⟩)
  refine (ex _).mpr ⟨(old_nat R' _).mpr mj,?_⟩
  intro x y mxy win
  obtain ⟨px',py'⟩ := (window_lift R' mF row mj).mp win
  refine lack ⟨x,y,mxy,?_,(probe_near mf md py).mp py'⟩
  by_cases left : u = V.empty
  · exact (probe_near mf md px).mp (px' left)
  exact fun l _ => (fixed left x y mxy).2.2 _

theorem closure_read {i₁ a₁ : W.obj} {i₂ a₂ H : W'.obj}
    (sp : Subproduct R R' p) (cs : CodeSupport R')
    (sq : ProdSet V.toSets V.omega V.omega Q) (cube : ProdSet V.toSets V.omega Q U)
    (book : Catalog V Q L J D f F)
    (eq : Identical R R' Q U A₁ B₁ C₁ A₂ B₂ C₂)
    (rank : Ranked W C₁) (hn : V.mem n V.omega)
    (dec : Decodes W i₁ A₁ B₁ C₁ (R.old n) a₁)
    (dec' : Decodes W' i₂ A₂ B₂ C₂ (R'.old n) a₂)
    (bd : Bounded W' G₂ (R'.old f) A₂ B₂ C₂)
    (inside : ∀ x y, W'.atPair G₂ x y → W'.mem x i₂ ∧ W'.mem y i₂)
    (ex : Excluded W' (R'.old F) (R'.old f) (R'.old u) G₂ H)
    (hx : W.mem x₁ i₁) (hy : W.mem y₁ i₁)
    (fixed : u ≠ V.empty → ∀ x y, W'.atPair G₂ x y → Matches R R' Q x₁ x)
    (miss : ∀ j, V.mem j V.omega → W'.mem (R'.old j) H →
       ¬ Window W (R.old F) (R.old f) (R.old u) (R.old j) x₁ y₁) :
    ∃ x y, W'.atPair G₂ x y ∧ (W.atPair a₁ x₁ y₁ ↔ W'.atPair a₂ x y) :=
  contact_reads sp cs sq cube book.2.2.2.1 book.2.2.2.2.1 eq rank hn dec dec' bd
    inside hx hy (window_contact book ex fixed miss)

theorem same_map (sig : Sigma V.toSets S c) :
    ∃ h, Meas V.toSets S c S c h ∧ ∀ z, V.mem z S → V.app h z = z := by
  obtain ⟨T,hT⟩ := V.relate S S (V.env S) (fun z => z 1 = z 0) (by sets16410)
  obtain ⟨h,mh,val⟩ := select hT (fun z mz => ⟨z,mz,rfl⟩)
  have idn (z) (mz : V.mem z S) : V.app h z = z := val _ mz
  refine ⟨h,⟨mh,?_⟩,idn⟩
  intro a ha
  refine ⟨a,ha,?_⟩
  intro z
  have sub := (V.laws.power_spec _ _).mp (sig.1 _ ha)
  exact ⟨fun m => ⟨sub _ m,by rw [idn _ (sub _ m)]; exact m⟩,
         fun m => idn _ m.1 ▸ m.2⟩

end
end IU11121.Spectra.FreshRows
