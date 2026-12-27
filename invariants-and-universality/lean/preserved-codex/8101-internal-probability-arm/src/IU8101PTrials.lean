import IU8101PTelescope
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν E Z U W θ : M.obj}

def weaker (M : Model.{u}) (X μ : M.obj) (i : N M) (W : M.obj) :=
  M.sub (read M (read M μ i.v) W) (read M (read M μ i.v) (ClopenDiff M (read M X i.v) W))

def trial (M : Model.{u}) (X μ : M.obj) (i : N M) (W : M.obj) :=
  if ProperRow M X μ i W then
    if weaker M X μ i W then W else ClopenDiff M (read M X i.v) W
  else read M X i.v

theorem vTrial (X μ : M.obj) {i : Γ → N M} {W : Γ → M.obj} (n : Num A i) (w : V A W) :
    V A (fun z => trial M X μ (i z) (W z)) := by
  let y := (V.const X).rd n.v
  let l := (V.const μ).rd n.v
  have d : D A (fun z => weaker M X μ (i z) (W z)) :=
    D.all (((V.last _).mem (l.rd w).up).imp ((V.last _).mem (l.rd (vClopenDiff y w)).up))
  exact V.ite (properD _ _ n w) (V.ite d w (vClopenDiff y w)) y

def Trials (M : Model.{u}) (X Dm E μ Z : M.obj) :=
  On M M.omega Z ∧ ∀ i : N M, let W := read M Z i.v
    Event (space M (read M X i.v) (read M Dm i.v)) W ∧
    Preserved M (read M X i.v) (read M E i.v) W ∧
    (RowErgodic M X Dm E μ i → W = read M X i.v) ∧
    (¬ RowErgodic M X Dm E μ i → ProperRow M X μ i W ∧ weaker M X μ i W)

theorem row_top (Y d : M.obj) : Event (space M Y d) Y :=
  open_event (fun _ h => h) (fun _ _ => ⟨0,fun x _ => x.property⟩)

theorem select_trials (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν) :
    ∃ Z, Trials M X Dm E μ Z := by
  obtain ⟨W,_,b⟩ := choose_options ad c s m
  have t := tab_spec M.omega (vTrial X μ (Num.norm (V.root M)) ((V.const W).rd (V.root M)))
  refine ⟨_,t.1,fun i => ?_⟩
  obtain ⟨a,y,o⟩ := b i
  rw [t.2 _ i.ok,asN_v]
  by_cases g : RowErgodic M X Dm E μ i
  · rw [trial,ite_eq_right (fun k => o.mp k g)]
    exact ⟨row_top _ _,fun _ _ e f _ => iff_of_true e f,fun _ => rfl,fun l => (l g).elim⟩
  have j := o.mpr g
  rw [trial,ite_eq_left j]
  by_cases z : weaker M X μ i (read M W i.v)
  · rw [ite_eq_left z]
    exact ⟨a,y,fun k => (g k).elim,fun _ => ⟨j,z⟩⟩
  rw [ite_eq_right z]
  have d := diff_event (row_top _ _) a
  have e : ClopenDiff M (read M X i.v) (ClopenDiff M (read M X i.v) (read M W i.v)) =
      read M W i.v := by
    apply M.ext
    intro x
    rw [clopenDiff_spec,clopenDiff_spec]
    exact ⟨fun h => by by_contra no;exact h.2 ⟨h.1,no⟩,fun h => ⟨a.1 _ h,fun v => v.2 h⟩⟩
  refine ⟨d,?_,fun k => (g k).elim,fun _ => ?_⟩
  · intro x v hx hv l
    rw [clopenDiff_spec,clopenDiff_spec,and_iff_right hx,and_iff_right hv,y x v hx hv l]
  unfold ProperRow weaker
  rw [e]
  exact ⟨⟨j.2,j.1⟩,(cut_comparable ((s.2 i).cuts _ a) ((s.2 i).cuts _ d)).resolve_left z⟩

def changed (M : Model.{u}) (X μ Z : M.obj) (i : N M) :=
  if ProperRow M X μ i (read M Z i.v) then tilt M (read M X i.v) (read M μ i.v) (read M Z i.v)
    (RationalCut M (successQ i)) (RationalCut M (errorQ i))
  else read M μ i.v

def EquivalentRows (M : Model.{u}) (X Dm μ θ : M.obj) :=
  ∀ i : N M, ∀ W, Event (space M (read M X i.v) (read M Dm i.v)) W →
    (read M (read M μ i.v) W = M.empty ↔ read M (read M θ i.v) W = M.empty)

def Rare (M : Model.{u}) (X θ Z : M.obj) :=
  ∀ i : N M, M.sub (read M (read M θ i.v) (ClopenDiff M (read M X i.v) (read M Z i.v)))
    (RationalCut M (errorQ i))

theorem changed_supply (p : Codes M X Dm C R) (s : Supplied M X Dm μ)
    (z : Trials M X Dm E μ Z) :
    ∃ θ, Supplied M X Dm θ ∧ EquivalentRows M X Dm μ θ ∧ Rare M X θ Z ∧
      ∀ i : N M, read M θ i.v = changed M X μ Z i := by
  have v : V (base M) (fun x => changed M X μ Z (asN M x)) := by
    let n := Num.norm (V.root M)
    let w := (V.const Z).rd n.v
    exact V.ite (properD _ _ n w) (vTilt ((V.const X).rd n.v) ((V.const μ).rd n.v) w
      (vSuccess n) (vError n)) ((V.const μ).rd n.v)
  let θ := tab M M.omega (fun x => changed M X μ Z (asN M x))
  have l (i : N M) : read M θ i.v = changed M X μ Z i := by
    unfold θ;rw [(tab_spec _ v).2 _ i.ok,asN_v]
  have k (i : N M) :
      ChartLaw (space M (read M X i.v) (read M Dm i.v)) (read M θ i.v) ∧
      M.sub (read M (read M θ i.v) (ClopenDiff M (read M X i.v) (read M Z i.v)))
        (RationalCut M (errorQ i)) ∧
      ∀ W, Event (space M (read M X i.v) (read M Dm i.v)) W →
        (read M (read M μ i.v) W = M.empty ↔ read M (read M θ i.v) W = M.empty) := by
    obtain ⟨e,_,g,a⟩ := z.2 i
    rw [l,changed]
    split
    · rename_i h
      obtain ⟨d,b,c⟩ := tilt_law (p.atCoord i) (s.2 i) e h.1 h.2 (rationalCut_mem _) (rational_positive _)
        (rationalCut_mem _) (rational_positive _) (total_weight i)
      exact ⟨d,by rw [b];exact fun _ t => t,c⟩
    rename_i h
    have y := g (by by_contra no;exact h (a no).1)
    have d : ClopenDiff M (read M X i.v) (read M Z i.v) = M.empty := by
      rw [y]
      apply M.ext
      intro x
      rw [clopenDiff_spec]
      exact iff_of_false (fun r => r.2 r.1) (M.empty_spec _)
    exact ⟨s.2 i,by rw [d,(s.2 i).empty];exact fun _ t => (M.empty_spec _ t).elim,fun _ _ => Iff.rfl⟩
  exact ⟨θ,⟨(tab_spec M.omega v).1,fun i => (k i).1⟩,fun i => (k i).2.2,fun i => (k i).2.1,l⟩

end IU8101.FO.Probability
