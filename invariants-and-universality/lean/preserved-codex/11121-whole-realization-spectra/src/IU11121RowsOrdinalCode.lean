import IU11121RowsPreserve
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


theorem one_ord (V : ZFCModel.{0}) : V.Ordinal V.omegaOne :=
  V.laws.omegaOne_spec.1.1

theorem next_countable (ma : V.mem a V.omegaOne) : V.mem (V.succ a) V.omegaOne := by
  have inf : V.InfiniteCard V.omegaOne := ⟨V.laws.omegaOne_spec.1,.inr V.laws.omegaOne_spec.2.1⟩
  obtain ⟨d,md,ad⟩ := larger inf ma

  have child : ∃ t, V.mem t V.omegaOne ∧ V.mem a t ∧
      ∀ w, V.mem w t → ¬ V.mem a w := by
    obtain ⟨s,hs⟩ := V.cut V.omegaOne (V.env a) (fun z => V.mem (z 1) (z 0)) (by sets16410)
    obtain ⟨t,mt,first⟩ := V.laws.foundation s
      (nonempty_set ((hs d).mpr ⟨md,ad⟩))
    obtain ⟨m,n⟩ := (hs _).mp mt
    exact ⟨_,m,n,fun w mw h => first _ mw ((hs _).mpr ⟨(one_ord V).1 _ m _ mw,h⟩)⟩
  obtain ⟨t,mt,at',first⟩ := child
  have eq : V.succ a = t := by
    apply V.laws.ext
    intro w
    rw [V.mem_succ]
    constructor
    · rintro (m|rfl)
      · exact (one_ord V).2.1 _ mt _ at' _ m
      exact at'
    intro mw
    rcases (ord_mem (one_ord V) mt).2.2 _ _ mw at' with e|m|m
    · exact .inr e
    · exact .inl m
    exact (first _ mw m).elim
  exact eq.symm ▸ mt

def Listings (V : ZFCModel.{0}) (F J : V.obj) :=
  V.Map F V.omegaOne (V.power J) ∧ ∀ a, V.mem a V.omegaOne →
    V.Map (V.app F a) V.omega (V.succ a) ∧ V.Onto (V.app F a) V.omega (V.succ a)

theorem choose_listings (V : ZFCModel.{0}) : ∃ F J, Listings V F J := by
  obtain ⟨J,hJ⟩ := V.cartesian V.omega V.omegaOne
  obtain ⟨T,hT⟩ := V.relate V.omegaOne (V.power J) (V.env V.omega)
    (fun z => ∃ s, s = V.succ (z 0) ∧ V.Map (z 1) (z 2) s ∧ ∀ y, V.mem y s → ∃ n, V.mem n (z 2) ∧ V.atPair (z 1) n y)
    (by sets16410)
  obtain ⟨F,mF,ev⟩ := select hT (by
    intro a ma
    have ms := next_countable ma
    obtain ⟨f,mf,onto⟩ := onto_of_small (below_one ms) ⟨a,(V.mem_succ _ _).mpr (.inr rfl)⟩
    refine ⟨f,(V.laws.power_spec _ _).mpr ?_,_,rfl,mf,?_⟩
    · intro z mz
      obtain ⟨n,mn,eq⟩ := mf.1 _ mz
      exact (hJ _).mpr ⟨_,_,mn,(one_ord V).1 _ ms _ (mf.2 _ mn).1,eq⟩
    intro y my
    obtain ⟨n,mn,rfl⟩ := onto _ my
    exact ⟨_,mn,(mf.2 _ mn).2⟩)
  refine ⟨_,_,mF,?_⟩
  intro a ma
  obtain ⟨s,rfl,h⟩ := ev a ma
  refine ⟨h.1,?_⟩
  intro y my
  obtain ⟨n,mn,read⟩ := h.2 y my
  exact ⟨_,mn,map_at h.1 read⟩

end
end IU11121.Spectra.FreshRows
