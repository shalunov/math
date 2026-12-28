import IU11121RowsAleph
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


theorem sequence_codes (cw : V.InfiniteCard w) (small : V.AtMost Y (V.power w))
    (maps : ∀ f, V.mem f F ↔ V.Map f V.omega Y) : V.AtMost F (V.power w) := by
  obtain ⟨a,ma,ia⟩ := small
  obtain ⟨T,ct⟩ := V.cartesian V.omega w
  obtain ⟨r,hr⟩ := V.relate F (V.power T) (push a (push V.omega (V.env w)))
    (fun z => ∀ n t, V.mem n (z 3) → V.mem t (z 4) →
      (V.atPair (z 1) n t ↔ ∃ y u, V.atPair (z 0) n y ∧ V.atPair (z 2) y u ∧ V.mem t u))
    (by sets16410)
  have read (f d) (mf : V.Map f V.omega Y) (h : ∀ n t, V.mem n V.omega → V.mem t w →
      (V.atPair d n t ↔ ∃ y u, V.atPair f n y ∧ V.atPair a y u ∧ V.mem t u))
      (n) (hn : V.mem n V.omega) (t) (ht : V.mem t w) :
      V.atPair d n t ↔ V.mem t (V.app a (V.app f n)) := by
    rw [h n t hn ht]
    constructor
    · rintro ⟨y,u,e,h',hit⟩
      rw [map_at mf e,map_at ma h']
      exact hit
    exact fun hit => ⟨_,_,(mf.2 _ hn).2,(ma.2 _ (mf.2 _ hn).1).2,hit⟩
  refine ZFCModel.trans (disjoint_codes hr ?_ ?_)
    (power_mono (prod_size cw ct (small_omega cw) (V.refl_bound w)))
  · intro f _
    obtain ⟨d,hd⟩ := V.cut T (push f (V.env a)) (fun z =>
      ∃ n t y u, z 0 = V.ordered n t ∧ V.atPair (z 1) n y ∧
      V.atPair (z 2) y u ∧ V.mem t u) (by sets16410)
    refine ⟨d,(V.laws.power_spec _ _).mpr (fun _ h => ((hd _).mp h).1),?_⟩
    intro n t hn ht
    constructor
    · intro e
      obtain ⟨_,n',t',y,u,eq,h⟩ := (hd _).mp e
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨y,u,h⟩
    exact fun ⟨y,u,h⟩ => (hd _).mpr ⟨(ct _).mpr ⟨_,_,hn,ht,rfl⟩,n,t,y,u,rfl,h⟩
  intro f g d hf hg _ h k
  have mf := (maps f).mp hf
  have mg := (maps g).mp hg
  have eq (n) (mn : V.mem n V.omega) : V.app f n = V.app g n := by
    apply ia _ _ (mf.2 _ mn).1 (mg.2 _ mn).1
    apply V.laws.ext
    intro t
    by_cases ht : V.mem t w
    · exact (read _ _ mf h _ mn _ ht).symm.trans (read _ _ mg k _ mn _ ht)
    exact iff_of_false (fun hit => ht ((V.laws.power_spec _ _).mp
      (ma.2 _ (mf.2 _ mn).1).1 _ hit)) (fun hit => ht ((V.laws.power_spec _ _).mp
      (ma.2 _ (mg.2 _ mn).1).1 _ hit))
  apply V.laws.ext
  intro t
  constructor
  · intro mt
    obtain ⟨i,mi,rfl⟩ := mf.1 t mt
    rw [eq _ mi]
    exact (mg.2 _ mi).2
  intro mt
  obtain ⟨i,mi,rfl⟩ := mg.1 t mt
  rw [← eq _ mi]
  exact (mf.2 _ mi).2

theorem countable_power (cw : V.InfiniteCard w) (pk : V.Equinum (V.power w) k)
    (sm : V.AtMost Y k) (maps : ∀ f, V.mem f F ↔ V.Map f V.omega Y) :
    V.AtMost F k :=
  ZFCModel.trans (sequence_codes cw (ZFCModel.trans sm (sym_bound pk)) maps) (small_of_equinum pk)

end
end IU11121.Spectra.FreshRows
