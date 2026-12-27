import IU11121RowsProbeMass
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


variable {A' B' μ' S' E' : W.obj}

def Fits {V W : ZFCModel.{0}} {k : V.obj} (R : RandomOver V W k)
    (A μ s : V.obj) (A' B' μ' : W.obj) :=
  ∀ u, V.sub u s → ∀ a, Cup V u A a → ∀ e, W.mem e B' →
    (∀ j, V.mem j u → W.sub (W.app A' (R.old j)) e) →
      W.sub (R.old (V.app μ a)) (W.app μ' e)

def RawFits (W : ZFCModel.{0}) (A μ s A' B' μ' L : W.obj) :=
  ∀ u a c e t, W.mem u L → W.sub u s → Cup W u A a → W.atPair μ a c →
    W.mem e B' → W.atPair μ' e t →
    (∀ j v, W.mem j u → W.atPair A' j v → W.sub v e) → W.sub c t

theorem cup_lift (R : RandomOver V W k) (mA : V.Map A V.omega b)
    (su : V.sub u V.omega) (cup : Cup V u A a) :
    Cup W (R.old u) (R.old A) (R.old a) := by
  obtain ⟨m,l⟩ := lift_map R mA
  rw [cup_iff m (lift_sub R su)]
  intro z
  constructor
  · intro h
    obtain ⟨x,mx,rfl⟩ := (R.membership _ _).mp h
    obtain ⟨j,mj,hit⟩ := (cup_iff mA su).mp cup _ |>.mp mx
    exact ⟨_,(lift_mem R _ _).mpr mj,by rw [l _ (su _ mj),lift_mem];exact hit⟩
  rintro ⟨j,mj,hit⟩
  obtain ⟨i,mi,rfl⟩ := (R.membership _ _).mp mj
  rw [l i (su _ mi)] at hit
  obtain ⟨x,mx,rfl⟩ := (R.membership _ _).mp hit
  exact (lift_mem R _ _).mpr (((cup_iff mA su).mp cup _).mpr ⟨i,mi,mx⟩)

theorem cup_unique (a₁ : Cup V u A a) (a₂ : Cup V u A b) : a = b :=
  V.laws.ext _ _ fun z => (a₁ z).trans (a₂ z).symm

theorem raw_fits_iff (pr : Probability V.toSets S b μ) (pr' : Probability W.toSets S' B' μ')
    (mA : V.Map A V.omega b) (mA' : W.Map A' W.omega B') (list : Lists V L)
    (fs : FiniteSubset V.toSets s V.omega) :
    RawFits W (R.old A) (R.old μ) (R.old s) A' B' μ' (R.old L) ↔ Fits R A μ s A' B' μ' := by
  obtain ⟨_,mm⟩ := pr.2.1
  obtain ⟨_,mm'⟩ := pr'.2.1
  constructor
  · intro h u sub a cup e me covered
    have su : V.sub u V.omega := fun _ m => fs.1 _ (sub _ m)
    obtain ⟨c,mc,cup'⟩ := slice_cup pr.1 (sub_bound su) mA su
    obtain rfl := cup_unique cup cup'
    have ml := list.sub ((list _).mpr fs) sub
    refine h _ _ _ _ _ ((lift_mem R _ _).mpr ml) (lift_sub R sub) (cup_lift R mA su cup)
      ((lift_edge R _ _ _).mpr (mm.2 _ mc).2) me (mm'.2 _ me).2 ?_
    intro j v mj ev
    obtain ⟨i,mi,rfl⟩ := (R.membership _ _).mp mj
    rw [← map_at mA' ev]
    exact covered _ mi
  intro h u a c e t ml sub cup val me val' cov
  obtain ⟨v,lv,rfl⟩ := (R.membership _ _).mp ml
  have sv := ((list _).mp lv).1
  obtain ⟨x,mx,cx⟩ := slice_cup pr.1 (sub_bound sv) mA sv
  obtain rfl := cup_unique cup (cup_lift R mA sv cx)
  rw [← map_at mm' val',← map_at (lift_map R mm).1 val,(lift_map R mm).2 _ mx]
  exact h v (sub_old R sub) x cx e me
    (fun j mj => cov _ _ ((lift_mem R _ _).mpr mj) (mA'.2 _ ((old_nat R _).mpr (sv _ mj))).2)

end
end IU11121.Spectra.FreshRows
