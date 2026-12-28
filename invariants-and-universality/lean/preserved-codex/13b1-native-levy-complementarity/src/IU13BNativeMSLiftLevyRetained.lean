import IU13BNativeMSLiftLevySequence

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom IU13B.ModelBT.Wadge.Projective
open IU11121.Forcing IU11121.Extension
namespace IU13B1.Large
variable {M : ZFCModel.{0}}

section GenericTower
variable {P : IU11121.Forcing.Order M.toSets}
variable (A : Presentation P) {G : Set M.obj} (g : Generic P G)
local notation "E" => extension A g

/-- Exact completeness, increasing-word mass and ultrafilter rows on
one actual internally coded finite measure tower. -/
def NativeFiniteMeasurePowers (V : ZFCModel.{0}) (k J : V.obj) : Prop :=
  ∀ n, V.mem n V.omega → PowerScope V n k (V.app J n) ∧
    CompleteOn V k (V.app J n) ∧ LargePred V (V.app J n) (IncreasingWord V n) ∧
    ∃ X, (∀ t, V.mem t X ↔ V.Map t n k) ∧
      PowerFilter V X (V.app J n) ∧ PowerDecision V X (V.app J n)

set_option maxRecDepth 2048 in
/-- Retain both original zero rows and the exact power facts on the
same towers whose lift comparison is constructed. The actual ground
finite power sequence and the actual receiving
finite power sequence of the extended normal measure agree by lift on
every internal finite support. The induction is an ordinary coded
induction of the receiving model itself, not external induction on Nat. -/
theorem native_small_extension_finite_power_sequence_retained {k U : M.obj}
    (u : Ultra M k U) (normal : NormalMeasure M k U)
    (ko : M.Ordinal k) (wk : M.mem M.omega k) (small : Small M k A.carrier) :
    ∃ (U' : (extension A g).obj) (B F C J : M.obj) (D H : (extension A g).obj),
      Ultra E (check A g k) U' ∧ NormalMeasure E (check A g k) U' ∧
      M.Map F M.omega B ∧ M.Map J M.omega C ∧ (extension A g).Map H (extension A g).omega D ∧
      M.app J M.empty = M.singleton (M.singleton M.empty) ∧
      (extension A g).app H (extension A g).empty =
        (extension A g).singleton ((extension A g).singleton (extension A g).empty) ∧
      (∀ n, M.mem n M.omega →
        SupportStock M n k (M.app F n) ∧
        FiniteSuccSpec M n U (M.app J n) (M.app F (M.succ n)) (M.app J (M.succ n))) ∧
      (∀ n, (extension A g).mem n (extension A g).omega →
        SupportStock E n (check A g k) ((extension A g).app (check A g F) n) ∧
        FiniteSuccSpec E n U' ((extension A g).app H n) ((extension A g).app (check A g F) ((extension A g).succ n)) ((extension A g).app H ((extension A g).succ n)) ∧
        NativeFiniteLiftAt E (check A g F) (check A g J) H n) ∧
      NativeFiniteMeasurePowers M k J ∧ NativeFiniteMeasurePowers E (check A g k) H := by
  let e : Inclusion M E := ⟨check A g,fun _ _ p => check_injective A g p,old_members A g⟩
  have k' : (extension A g).Ordinal (e.j k) := ord_image e ko
  have w' : (extension A g).mem (extension A g).omega (e.j k) := e.natural ▸ (e.mem _ _).mpr wk
  obtain ⟨U',u',normal',liftU⟩ := small_extension_normal_measure A g u normal ko wk small
  obtain ⟨B,F,fm,fs⟩ := native_finite_support_roster M k
  obtain ⟨C,J,jm,j0,jstep,jloc⟩ := finite_measure_ultrafilters u ko wk
  obtain ⟨D,H,hm,h0,hstep,hloc⟩ := finite_measure_ultrafilters u' k' w'
  have fE : (extension A g).Map (e.j F) (extension A g).omega (e.j B) := e.natural ▸ map_image e fm
  have jE : (extension A g).Map (e.j J) (extension A g).omega (e.j C) := e.natural ▸ map_image e jm
  have actual_gstep n (nw : M.mem n M.omega) :
      FiniteSuccSpec M n U (M.app J n) (M.app F (M.succ n)) (M.app J (M.succ n)) := by
    obtain ⟨X,x,s⟩ := jstep n nw
    have ex : X = M.app F (M.succ n) := M.laws.ext _ _ (fun t =>
      (x t).trans (supportMap_iff.symm.trans ((fs _ (M.laws.infinity.1.2 _ nw)) t).symm))
    exact ex ▸ s
  have actual_estock n (nw : (extension A g).mem n (extension A g).omega) :
      SupportStock E n (e.j k) ((extension A g).app (e.j F) n) := by
    obtain ⟨m,mw,rfl⟩ := (e.members _ _).mp (e.natural.symm ▸ nw)
    rw [app_image e fm mw]
    exact native_finite_support_check e mw (fs m mw)
  have actual_estep n (nw : (extension A g).mem n (extension A g).omega) :
      FiniteSuccSpec E n U' ((extension A g).app H n) ((extension A g).app (e.j F) ((extension A g).succ n)) ((extension A g).app H ((extension A g).succ n)) := by
    obtain ⟨X,x,s⟩ := hstep n nw
    have ex : X = (extension A g).app (e.j F) ((extension A g).succ n) := (extension A g).laws.ext _ _ (fun t =>
      (x t).trans (supportMap_iff.symm.trans ((actual_estock _ ((extension A g).laws.infinity.1.2 _ nw)) t).symm))
    exact ex ▸ s
  have basePos (T : M.obj) (ht : M.mem T U) : (extension A g).mem (e.j T) U' := by
    apply (liftU _).mpr
    exact ⟨sub_image e (u.sets _ ht),T,ht,fun _ h => h⟩
  have induction :
      ∀ n, (extension A g).mem n (extension A g).omega → NativeFiniteLiftAt E (e.j F) (e.j J) H n := by
    refine (extension A g).induct (push (e.j F) (push (e.j J) ((extension A g).env H)))
      (fun s => NativeFiniteLiftAt E (s 1) (s 2) (s 3) (s 0))
      (native_finite_lift_definable E) ?_ ?_
    · change NativeFiniteLiftAt E (e.j F) (e.j J) H (extension A g).empty
      intro X J₀ H₀ xj jj hj T
      rw [← map_at fE xj,← map_at jE jj,← map_at hm hj,← e.zero,
        app_image e fm M.laws.infinity.1.1,app_image e jm M.laws.infinity.1.1,e.zero]
      exact native_measure_lift_zero e (fs _ M.laws.infinity.1.1) j0 h0 T
    · intro n nw ih
      change NativeFiniteLiftAt E (e.j F) (e.j J) H n at ih
      change NativeFiniteLiftAt E (e.j F) (e.j J) H ((extension A g).succ n)
      intro X Jn Hn xn jn hn T
      have ns := (extension A g).laws.infinity.1.2 _ nw
      obtain ⟨m,mw,rfl⟩ := (e.members _ _).mp (e.natural.symm ▸ nw)
      have ms := M.laws.infinity.1.2 _ mw
      have mF : (extension A g).app (e.j F) ((extension A g).succ (e.j m)) = e.j (M.app F (M.succ m)) := by
        rw [←e.succ,app_image e fm ms]
      have mJ : (extension A g).app (e.j J) ((extension A g).succ (e.j m)) = e.j (M.app J (M.succ m)) := by
        rw [←e.succ,app_image e jm ms]
      have gp := (actual_gstep m mw)
      have ep : FiniteSuccSpec E (e.j m) U' ((extension A g).app H (e.j m))
          (e.j (M.app F (M.succ m))) ((extension A g).app H ((extension A g).succ (e.j m))) :=
        mF ▸ actual_estep (e.j m) nw
      have prev (S : M.obj) (s : M.mem S (M.app J m)) : (extension A g).mem (e.j S) ((extension A g).app H (e.j m)) := by
        apply (ih _ _ _ (fE.2 _ nw).2 (jE.2 _ nw).2 (hm.2 _ nw).2 _).mpr
        have sc (t : M.obj) (tS : M.mem t S) : M.mem t (M.app F m) :=
          ((fs m mw t).trans supportMap_iff).mpr ((jloc m mw).1 _ _ s tS)
        exact ⟨(app_image e fm mw).symm ▸ sub_image e sc,e.j S,
          (app_image e jm mw).symm ▸ (e.mem _ _).mpr s,fun _ h => h⟩
      obtain ⟨q,comp,_,Y,y,fil,dec⟩ := jloc _ ms
      have ys : Y = M.app F (M.succ m) := M.laws.ext _ _ (fun t =>
        (y t).trans (supportMap_iff.symm.trans ((fs _ ms) t).symm))
      subst Y
      obtain ⟨lifted,_,ld,_,lr⟩ := small_extension_support_measure A g ko wk small fil dec comp (by
        intro S s t ts
        exact ((fs _ ms t).trans supportMap_iff).mpr (q _ _ s ts))
      obtain ⟨_,ec,_,Y,y,fl,_⟩ := hloc _ ns
      have ye' : Y = (extension A g).app (e.j F) ((extension A g).succ (e.j m)) :=
        (extension A g).laws.ext _ _ (fun t => (y t).trans
          (supportMap_iff.symm.trans ((actual_estock _ ns) t).symm))
      have ye := ye'.trans mF
      have el := native_lifted_finite_power_successor_equal e gp ep basePos prev lr ld (ye ▸ fl) ec k' w'
      rw [←map_at fE xn,←map_at jE jn,←map_at hm hn,mF,mJ,←el,lr]
      exact and_congr_right fun _ => ⟨fun ⟨B,b,s⟩ => ⟨e.j B,(e.mem _ _).mpr b,s⟩,
        fun ⟨B,b,s⟩ => by obtain ⟨Bu,bu,rfl⟩ := (e.members _ _).mp b; exact ⟨Bu,bu,s⟩⟩
  exact ⟨U',B,F,C,J,D,H,u',normal',fm,jm,hm,j0,h0,
    fun n nw => ⟨fs n nw,actual_gstep n nw⟩,
    fun n nw => ⟨actual_estock n nw,actual_estep n nw,induction n nw⟩,jloc,hloc⟩

end GenericTower

variable {δ κ : M.obj}

/-- The exact original delta-Levy collapse lifts one actual normal
measure on the higher original measurable together with its entire
finite power sequence. No external countability or ordinal assumption
is imposed on the input model or the two supplied internal cardinals. -/
theorem native_original_levy_finite_measure_sequence_retained
    (hδ : Inaccessible M δ) (dκ : M.mem δ κ) (hκ : Measurable M κ)
    {G : Set M.obj} (g : Generic (levyOrder M δ) G) :
    let A := levyPresentation M δ
    let E := extension A g
    ∃ (U B F C J : M.obj) (U' D H : E.obj),
      Ultra M κ U ∧ NormalMeasure M κ U ∧
      Ultra E (check A g κ) U' ∧ NormalMeasure E (check A g κ) U' ∧
      M.Map F M.omega B ∧ M.Map J M.omega C ∧ E.Map H E.omega D ∧
      M.app J M.empty = M.singleton (M.singleton M.empty) ∧
      E.app H E.empty = E.singleton (E.singleton E.empty) ∧
      (∀ n, M.mem n M.omega →
        SupportStock M n κ (M.app F n) ∧
        FiniteSuccSpec M n U (M.app J n) (M.app F (M.succ n)) (M.app J (M.succ n))) ∧
      (∀ n, E.mem n E.omega →
        SupportStock E n (check A g κ) (E.app (check A g F) n) ∧
        FiniteSuccSpec E n U' (E.app H n) (E.app (check A g F) (E.succ n)) (E.app H (E.succ n)) ∧
        NativeFiniteLiftAt E (check A g F) (check A g J) H n) ∧
      NativeFiniteMeasurePowers M κ J ∧ NativeFiniteMeasurePowers E (check A g κ) H := by
  obtain ⟨U,u,m⟩ := normalize_actual_measure hκ
  obtain ⟨U',B,F,C,J,D,H,u',m',fm,jm,hm,j0,h0,old,new,oldPower,newPower⟩ :=
    native_small_extension_finite_power_sequence_retained (levyPresentation M δ) g u m hκ.1.1 hκ.2.1
      ⟨δ,dκ,IU13B1.NativeProjection.levy_carrier_bound hδ⟩
  exact ⟨U,B,F,C,J,U',D,H,u,m,u',m',fm,jm,hm,j0,h0,old,new,oldPower,newPower⟩

end IU13B1.Large
