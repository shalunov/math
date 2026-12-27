import IU881DigitAction
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze.Block
open IU821FO IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw IU862.Native.Bridge
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6200000
set_option maxRecDepth 6400
variable {G B μ ν E X Y Z F L R T U H : M.obj} {p x : Real M} {a n w k : N M} {Dset : M.obj}
         {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M} {y : Γ → Real M} {f g : Γ → M.obj}
variable (d : HistoryData M) {b : N M}
variable {W P Q : Real M → M.obj}
open IU222FO.CertifiedRecoding
variable {l : N M} {c : N M} {m : Nat} {z : Real M}

variable (T₁ : Motion l m)

theorem Motion.rails (p : NativeFair M μ) (h : CutRails M W) :
    CutRails M (fun x => W (T₁.go x)) := by
  refine ⟨fun v => h.code (T₁.code v),fun _ => h.cut _,fun q => ?_⟩
  have e := (T₁.law p (h.test q)).1
  rw [event_congr (P:=fun z => cutHas (W (T₁.go z)) q)
    (fun v => (V.const _).mem (h.code (T₁.code v))) e
    (fun x => by rw [T₁.mem,tapeSet_real (h.has q).code])]
  exact e

theorem Motion.integral (p : NativeFair M μ) (h : CutRails M W) (f : M.mem F (ActualBorel M)) :
    railIntegral (fun z => W (T₁.go z)) μ (T₁.pull F) = railIntegral W μ F := by
  have u := T₁.rails p h
  have e := (T₁.law p f).1
  have y : railSum (fun z => W (T₁.go z)) μ (T₁.pull F) = railSum W μ F := by
    funext k
    apply accEq (railPartial u (fair_law p) e k) (railPartial h (fair_law p) f k) _ (pow k)
    intro i
    unfold railWeight
    apply congrArg (CutMul M _)
    rw [← (T₁.law p (rail_piece h f k i)).2]
    apply congrArg (read M μ)
    symm
    apply event_congr (P:=fun z => M.mem (T₁.go z).v (railPiece W F k i))
      (fun v => (T₁.code v).v.mem (V.const _)) (rail_piece u e k i)
    intro x
    simp only [railPiece,tapeMeet_spec,clopenDiff_spec,Motion.mem,rail_upper_congr u h x (T₁.go x) rfl]
  rw [railIntegral,railIntegral,y]

def otherHistory (a : N M) (E : M.obj) :=
  marked M a (T₁.pull (obsPull M d.G d.B E))

theorem other_borel (a : N M) (e : M.mem E (ActualBorel M)) :
    M.mem (otherHistory d T₁ a E) (ActualBorel M) :=
  marked_borel a (T₁.law d.m (pull_borel d.e e)).1

theorem other_history (h : Level (start l m k) a) (e : M.mem E (ActualBorel M)) :
    otherHistory d T₁ a E = T₁.pull (historyEvent d (T₁.image a) E) := by
  symm
  apply event_congr (P:=fun z => M.mem (T₁.go z).v (historyEvent d (T₁.image a) E))
    (fun v => (T₁.code v).v.mem (V.const _)) (other_borel d T₁ a e)
  intro z
  rw [history_mem,otherHistory,marked,tapeMeet_spec,T₁.mem,pull_mem,inputCell_spec,view_eq,view_eq,
    and_iff_right (show M.mem z.v (IU882.C M) from (M.power_spec _ _).mpr z.sub),
    and_iff_right (show M.mem (T₁.go z).v (IU882.C M) from (M.power_spec _ _).mpr (Real.sub _)),
    T₁.mapsWord h]
  rfl

def transformed (a c : N M) (x : Real M) :=
  raw d m (T₁.image a) (T₁.image c) (observes d (T₁.go x))

theorem other_test (ad : AD M) (h : Level (start l m k) a) (v : belowWord m a c)
    (e : M.mem E (ActualBorel M)) :
    UnitRail M (transformed d T₁ a c) ∧
    railIntegral (transformed d T₁ a c) d.μ (otherHistory d T₁ a E) =
      read M d.μ (otherHistory d T₁ c E) := by
  have y := T₁.mapsLevel h
  have z := T₁.mapsChild h v
  have p := (raw_unit d ad y z).tape d
  refine ⟨⟨T₁.rails d.m p.r,fun _ => p.b _⟩,?_⟩
  rw [other_history d T₁ h e,other_history d T₁ (at_next h v) e]
  exact (T₁.integral d.m p.r (history_borel d _ e)).trans
    ((raw_test d ad y z e).trans (T₁.law d.m (history_borel d _ e)).2.symm)

def prefixFlip (l n : N M) (s : 0 < width M m) : Motion l m :=
  ⟨s,orbitFlip n,orbitFlip n,orbitFlip_invol n,orbitFlip_invol n,orbitFlip_rv n,orbitFlip_rv n,
    orbitFlip_prefix n,orbitFlip_prefix n⟩

theorem eligible_prefix (l n : N M) (s : 0 < width M m) :
    eligible d (prefixFlip l n s) :=
  ⟨IU882.C M,⟨(actualBorel_sigma _).2.1,d.m.1.2.2.1⟩,fun x _ => flip_join_degree d.p n x⟩

theorem prefix_image (p : n < l) (e : 0 < width M m) (x : Real M)
    (u : belowWord m (Cyl x (start l m k)) c) {i : N M} (z : i < width M m) :
    symbol l m k ((prefixFlip l n e).image c) i = symbol l m k c i := by
  obtain ⟨y,rfl,_⟩ := child_prefix x u
  rw [Motion.image_cyl,symbol_bit _ _ z,symbol_bit _ _ z]
  change bit (orbitFlip n y) _ = _
  have g : n < lineSlot (plus l i) (width M m) k := tll p (ll (leP _ _) (leP _ _))
  rw [orbitFlip_bit,ite_eq_right (Ne.symm (ne_of_lt g))]

end IU881.Freeze.Block
