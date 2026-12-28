import IU11121RowsWideCofinality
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

open IU16410.CohenRealization

theorem high_club_point (club : Forcing.Club V.toSets V.omegaTwo C)
    (ma : V.mem a V.omegaTwo) (mx : V.mem x V.omegaTwo) :
    ∃ b, V.mem b C ∧ V.mem a b ∧ V.mem x b := by
  rcases V.laws.omegaTwo_spec.1.1.2.2 _ _ ma mx with e|h|h
  · obtain ⟨b,m,t⟩ := club.2.1 _ ma
    exact ⟨_,m,t,e ▸ t⟩
  · obtain ⟨b,m,t⟩ := club.2.1 _ mx
    exact ⟨_,m,(ord_mem V.laws.omegaTwo_spec.1.1 (club.1 _ m)).1 _ t _ h,t⟩
  obtain ⟨b,m,t⟩ := club.2.1 _ ma
  exact ⟨_,m,t,(ord_mem V.laws.omegaTwo_spec.1.1 (club.1 _ m)).1 _ t _ h⟩

def ClubBound (V : ZFCModel.{0}) (w F a x t : V.obj) :=
  ∀ i, V.mem i w → ∃ C y, V.atPair F i C ∧ V.mem y C ∧ V.mem a y ∧ V.mem x y ∧ V.mem y t

theorem club_bound (mf : V.Map F V.omegaOne X)
    (clubs : ∀ i, V.mem i V.omegaOne → Forcing.Club V.toSets V.omegaTwo (V.app F i))
    (ma : V.mem a V.omegaTwo) (mx : V.mem x V.omegaTwo) :
    ∃ t, V.mem t V.omegaTwo ∧ ClubBound V V.omegaOne F a x t := by
  obtain ⟨r,hr⟩ := V.relate V.omegaOne V.omegaTwo (push F (push a (V.env x)))
    (fun z => ∃ C, V.atPair (z 2) (z 0) C ∧ V.mem (z 1) C ∧ V.mem (z 3) (z 1) ∧ V.mem (z 4) (z 1))
    (by sets16410)
  obtain ⟨g,mg,ev⟩ := select hr (by
    intro i mi
    obtain ⟨b,m,u,v⟩ := high_club_point (clubs _ mi) ma mx
    exact ⟨b,(clubs _ mi).1 _ m,_,(mf.2 _ mi).2,m,u,v⟩)
  have one : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  obtain ⟨t,mt,b⟩ := bounded_next one V.laws.omegaTwo_spec (V.refl_bound _) mg
  refine ⟨t,mt,?_⟩
  intro i mi
  obtain ⟨C,k,m,u,v⟩ := ev i mi
  exact ⟨C,_,k,m,u,v,b _ mi⟩

theorem common_clubs (mf : V.Map F V.omegaOne X)
    (clubs : ∀ i, V.mem i V.omegaOne → Forcing.Club V.toSets V.omegaTwo (V.app F i))
    (ma : V.mem a V.omegaTwo) :
    ∃ d, V.mem d V.omegaTwo ∧ V.Cofinality V.omegaOne d ∧ V.mem a d ∧
      ∀ i, V.mem i V.omegaOne → V.mem d (V.app F i) := by
  obtain ⟨r,hr⟩ := V.relate V.omegaTwo V.omegaTwo (push V.omegaOne (push F (V.env a)))
    (fun z => ClubBound V (z 2) (z 3) (z 4) (z 0) (z 1)) (by unfold ClubBound;sets16410)
  obtain ⟨f,m,ev⟩ := select hr (fun _ mx => club_bound mf clubs ma mx)
  obtain ⟨d,md,h⟩ := wide_closure m
  have ord := ord_mem V.laws.omegaTwo_spec.1.1 md
  have get (x) (mx : V.mem x d) (i) (mi : V.mem i V.omegaOne) :
      ∃ y, V.mem y (V.app F i) ∧ V.mem y d ∧ V.mem a y ∧ V.mem x y := by
    obtain ⟨g,mg,eg⟩ := fixed_map mx V.omega
    obtain ⟨b,mb,u,k⟩ := h.2 _ mg
    have xb := k _ V.laws.infinity.1.1
    rw [eg _ V.laws.infinity.1.1] at xb
    have z : ClubBound V V.omegaOne F a b (V.app f b) :=
      ev b (V.laws.omegaTwo_spec.1.1.1 _ md _ mb)
    obtain ⟨C,y,v,my,ay,by',lt⟩ := z i mi
    have yd := ord.1 _ u _ lt
    rw [map_at mf v]
    exact ⟨_,my,yd,ay,(ord_mem ord yd).1 _ by' _ xb⟩
  obtain ⟨_,_,m₀,a₀,_⟩ := get _ h.1 _ V.laws.omegaOne_spec.2.1
  refine ⟨d,md,wide_cofinality md h,ord.1 _ m₀ _ a₀,?_⟩
  intro i mi
  apply (clubs _ mi).2.2 d md (nonempty_set h.1)
  intro x mx
  obtain ⟨y,my,yd,_,xy⟩ := get _ mx _ mi
  exact ⟨y,my,yd,xy⟩

end
end IU11121.Spectra.FreshRows
