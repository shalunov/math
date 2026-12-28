import IU11121RowsSequences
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


theorem support_family (cw : V.InfiniteCard w) (pk : V.Equinum (V.power w) k)
    (sm : V.AtMost j k) (T : V.obj)
    (all : ∀ s, V.mem s T → V.sub s j ∧ V.AtMost s V.omega ∧ ∃ z, V.mem z s) :
    V.AtMost T k := by
  obtain ⟨F,hF⟩ := V.map_space V.omega j
  obtain ⟨r,hr⟩ := V.relate T F (V.env V.omega)
    (fun z => V.Map (z 1) (z 2) (z 0) ∧ ∀ y, V.mem y (z 0) → ∃ i, V.mem i (z 2) ∧ V.atPair (z 1) i y) (by sets16410)
  refine ZFCModel.trans (disjoint_codes hr ?_ ?_) (countable_power cw pk sm hF)
  · intro s ms
    obtain ⟨sub,m,ne⟩ := all s ms
    obtain ⟨f,mf,h⟩ := onto_of_small m ne
    refine ⟨f,(hF _).mpr ⟨mf.1,fun i mi => ⟨sub _ (mf.2 _ mi).1,(mf.2 _ mi).2⟩⟩,mf,?_⟩
    intro y my
    obtain ⟨i,mi,rfl⟩ := h _ my
    exact ⟨i,mi,(mf.2 _ mi).2⟩
  rintro s t f _ _ _ ⟨ms,os⟩ ⟨mt,ot⟩
  apply V.laws.ext
  intro z
  constructor
  · intro hit
    obtain ⟨i,_,e⟩ := os z hit
    exact (pair_domain mt e).2
  intro hit
  obtain ⟨i,_,e⟩ := ot z hit
  exact (pair_domain ms e).2

theorem binary_size (sp : Space V s y) (sm : V.AtMost s V.omega) :
    V.AtMost y (V.power V.omega) := by
  obtain ⟨T,ct⟩ := V.cartesian s V.two
  have two : V.mem V.two V.omega :=
    V.laws.infinity.1.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)
  have sub : V.sub y (V.power T) := by
    intro a ma
    have m := (sp _).mp ma
    apply (V.laws.power_spec _ _).mpr
    intro z mz
    obtain ⟨i,mi,eq⟩ := m.1 _ mz
    exact (ct _).mpr ⟨i,_,mi,(m.2 i mi).1,eq⟩
  exact ZFCModel.trans (sub_bound sub)
    (power_mono (prod_size (V := V) ⟨V.omega_card,.inl rfl⟩ ct sm (sub_bound (V.omega_ord.1 _ two))))

theorem supported_size (alg : Algebra V j x b) (sj : V.sub s j) (sm : V.AtMost s V.omega)
    (all : ∀ e, V.mem e T → V.mem e b ∧ Controls V x e s) :
    V.AtMost T (V.power (V.power V.omega)) := by
  obtain ⟨y,c,cut⟩ := build V s
  obtain ⟨f,mf,hf⟩ := restriction alg cut sj
  obtain ⟨g,mg,hg⟩ := filler_meas alg cut sj
  obtain ⟨r,hr⟩ := V.relate T (V.power y) (push f (V.env x))
    (fun z => ∀ a, V.mem a (z 0) ↔ V.mem a (z 3) ∧ ∃ d, V.atPair (z 2) a d ∧ V.mem d (z 1))
    (by sets16410)
  refine ZFCModel.trans (disjoint_codes hr ?_ ?_) (power_mono (binary_size cut.1 sm))
  · intro e me
    obtain ⟨mb,ctl⟩ := all _ me
    obtain ⟨a,ma,pre⟩ := mg.2 e mb
    have ok := recover alg cut sj mf.1 hf mg.1 hg mb ctl pre
    refine ⟨a,cut.2.1.1 _ ma,?_⟩
    intro t
    refine (ok _).trans (and_congr_right fun hit => ?_)
    exact ⟨fun h => ⟨_,(mf.1.2 _ hit).2,h⟩,fun ⟨_,e,h⟩ => (map_at mf.1 e).symm ▸ h⟩
  intro a d _ _ _ _ ha hd
  exact V.laws.ext _ _ fun z => (ha z).trans (hd z).symm

end
end IU11121.Spectra.FreshRows
