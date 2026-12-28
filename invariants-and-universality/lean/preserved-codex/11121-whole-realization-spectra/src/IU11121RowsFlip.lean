import IU11121RowsPureNecessary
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


def Flips (V : ZFCModel.{0}) (s u a t : V.obj) :=
  ∀ i, V.mem i u → (V.app a i = V.app t i ↔ ¬ V.mem i s)

theorem flip_on (s : V.obj) (ma : V.Map a u V.two) :
    ∃ t, V.Map t u V.two ∧ Flips V s u a t := by
  obtain ⟨R,hR⟩ := V.relate u V.two (push a (V.env s))
    (fun z => V.atPair (z 2) (z 0) (z 1) ↔ ¬ V.mem (z 0) (z 3)) (by sets16410)
  obtain ⟨t,mt,read⟩ := select hR (by
    intro j mj
    by_cases inside : V.mem j s
    · rcases (Forcing.two_iff V.laws _).mp (ma.2 _ mj).1 with l|l
      · exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inr rfl),
          iff_of_false (fun m => Forcing.one_ne V.laws ((map_at ma m).symm.trans l)) (fun n => n inside)⟩
      exact ⟨_,(Forcing.two_iff V.laws _).mpr (.inl rfl),
        iff_of_false (fun m => Forcing.one_ne V.laws (l.symm.trans (map_at ma m))) (fun n => n inside)⟩
    exact ⟨_,(ma.2 _ mj).1,iff_of_true (ma.2 _ mj).2 inside⟩)
  refine ⟨_,mt,fun i mi => ?_⟩
  exact ⟨fun e => (read _ mi).mp (e ▸ (ma.2 _ mi).2),fun n => map_at ma ((read _ mi).mpr n)⟩

theorem flip_all (s : V.obj) (sp : Space V j x) :
    ∃ h, V.Map h x x ∧ ∀ a, V.mem a x → Flips V s j a (V.app h a) := by
  obtain ⟨R,hR⟩ := V.relate x x (push j (V.env s))
    (fun z => ∀ t, V.mem t (z 2) →
      ((∃ y, V.atPair (z 0) t y ∧ V.atPair (z 1) t y) ↔ ¬ V.mem t (z 3))) (by sets16410)
  obtain ⟨h,mh,read⟩ := select hR (by
    intro a m
    have ma := (sp _).mp m
    obtain ⟨t,mt,val⟩ := flip_on s ma
    refine ⟨_,(sp _).mpr mt,fun i mi => ?_⟩
    refine Iff.trans ?_ (val i mi)
    exact ⟨fun ⟨_,l,r⟩ => (map_at ma l).trans (map_at mt r).symm,
      fun eq => ⟨_,(ma.2 _ mi).2,eq.symm ▸ (mt.2 _ mi).2⟩⟩)
  refine ⟨_,mh,fun a ma i mi => ?_⟩
  have l := (sp _).mp ma
  have r := (sp _).mp (mh.2 _ ma).1
  refine Iff.trans ?_ (read _ ma i mi)
  exact ⟨fun eq => ⟨_,(l.2 _ mi).2,eq.symm ▸ (r.2 _ mi).2⟩,
    fun ⟨_,h,k⟩ => (map_at l h).trans (map_at r k).symm⟩

theorem two_state (lu : V.mem u V.two) (lv : V.mem v V.two)
    (lx : V.mem x V.two) (ly : V.mem y V.two)
    (same : u = v ↔ x = y) : u = y ↔ v = x := by
  rcases (Forcing.two_iff V.laws _).mp lu with rfl|rfl <;>
    rcases (Forcing.two_iff V.laws _).mp lv with rfl|rfl <;>
    rcases (Forcing.two_iff V.laws _).mp lx with rfl|rfl <;>
    rcases (Forcing.two_iff V.laws _).mp ly with rfl|rfl <;>
    simp [Forcing.one_ne V.laws,(Forcing.one_ne V.laws).symm] at *

end
end IU11121.Spectra.FreshRows
