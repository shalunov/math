import IU11121RowsPartLaw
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


theorem part_bank (sd : Sigma V.toSets p d) (ed : V.sub e d) (cρ : ChargeE V d ρ)
    (mf : V.Map F i i) : ∃ H, ∀ f, V.mem f H ↔ PartLaw V i d e ρ F f := by
  obtain ⟨A,ca⟩ := V.map_space d (money V)
  obtain ⟨H,hH⟩ := V.cut A (push V.omega (push V.empty (push (money V)
    (push i (push d (push e (push ρ (V.env F))))))))
    (fun s => RawLaw V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7) (s 8) (s 0))
    (dRawLaw V 1 2 3 4 5 6 7 8 0)
  exact ⟨_,fun t => (hH t).trans ((and_iff_right_of_imp (fun r => (ca _).mpr r.1.1)).trans
    (part_iff_raw sd ed cρ mf))⟩

def RawBelow (V : ZFCModel.{0}) (f g : V.obj) :=
  ∀ a u v, V.atPair f a u → V.atPair g a v → V.sub u v

theorem raw_below_iff (cf : ChargeE V d f) (cg : ChargeE V d g) :
    RawBelow V f g ↔ BelowE V d f g := by
  refine ⟨fun h _ m => h _ _ _ (qty_at cf.1 m) (qty_at cg.1 m),?_⟩
  intro h a u v f' g'
  have m := (pair_domain cf.1 f').1
  rw [← map_at cf.1 f',← map_at cg.1 g',← qty_val cf.1 m,← qty_val cg.1 m]
  exact h _ m

def ChargeLine (V : ZFCModel.{0}) (d L : V.obj) :=
  ∀ f g, V.mem f L → V.mem g L → BelowE V d f g ∨ BelowE V d g f

theorem longest_line (hc : ∀ f, V.mem f H → ChargeE V d f) :
    ∃ L, V.sub L H ∧ ChargeLine V d L ∧
      ∀ g, V.mem g H → (∀ f, V.mem f L → BelowE V d f g) → V.mem g L := by
  obtain ⟨C,cs⟩ := V.cut (V.power H) (V.env H) (fun s => ∀ f g,
    V.mem f (s 0) → V.mem g (s 0) → RawBelow V f g ∨ RawBelow V g f)
    (by unfold RawBelow;int16410)
  have read (u) : V.mem u C ↔ V.sub u H ∧ ChargeLine V d u := by
    rw [cs,V.laws.power_spec]
    refine and_congr_right fun sub => forall_congr' fun f => forall_congr' fun g =>
      imp_congr_right fun mf => imp_congr_right fun mg => ?_
    exact or_congr (raw_below_iff (hc _ (sub _ mf)) (hc _ (sub _ mg)))
      (raw_below_iff (hc _ (sub _ mg)) (hc _ (sub _ mf)))
  have init := (read V.empty).mpr ⟨fun _ m => (V.laws.empty_spec _ m).elim,
    fun _ _ m => (V.laws.empty_spec _ m).elim⟩
  obtain ⟨L,mL,top⟩ := maximal init (fun _ _ _ m => (V.laws.empty_spec _ m).elim) (by
    intro u uc lc _
    refine (read _).mpr ⟨?_,?_⟩
    · intro w mw
      obtain ⟨j,mj,h⟩ := (V.laws.union_spec _ _).mp mw
      exact ((read _).mp (uc j mj)).1 _ h
    intro f g mf mg
    obtain ⟨j,mj,l,r⟩ := line_join lc mf mg
    exact ((read _).mp (uc j mj)).2 _ _ l r)
  obtain ⟨sub,line⟩ := (read _).mp mL
  refine ⟨L,sub,line,fun g mg bound => ?_⟩
  have more : V.mem (V.adjoin L g) C := by
    refine (read _).mpr ⟨fun w m => ((V.adjoin_iff _ _ _).mp m).elim
      (sub w) (fun h => h.symm ▸ mg),?_⟩
    intro u v mu mv
    rcases (V.adjoin_iff _ _ _).mp mu with l|rfl <;>
      rcases (V.adjoin_iff _ _ _).mp mv with r|rfl
    · exact line _ _ l r
    · exact .inl (bound _ l)
    · exact .inr (bound _ r)
    exact .inl (fun _ _ => le_rfl)
  have eq := top _ more (fun _ m => (V.adjoin_iff _ _ _).mpr (.inl m))
  exact eq ▸ (V.adjoin_iff L g g).mpr (.inr rfl)

end
end IU11121.Spectra.FreshRows
