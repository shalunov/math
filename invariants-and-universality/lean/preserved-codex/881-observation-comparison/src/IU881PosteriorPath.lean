import IU881PosteriorStops
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Freeze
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

def RailBank (M : Model.{u}) (H : N M → Real M → M.obj) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {y : Γ → Real M},
    Num A i → RV A y → V A (fun t => H (i t) (y t))

variable {J : N M → Real M → M.obj}

def alongHistory (J : N M → Real M → M.obj) (k : N M) (x : Real M) :=
  J (Cyl x k) (observes d x)

theorem along_code (c : RailBank M J) : RailBank M (alongHistory d J) :=
  fun i v => c (cylD v i) (observationV _ _ v)

theorem along_unit (c : RailBank M J) (k : N M) (p : ∀ a, Level k a → UnitRail M (J a)) :
    UnitRail M (alongHistory d J k) := by
  refine ⟨⟨fun v => along_code d c (Num.const k) v,fun x => (p _ ⟨x,rfl⟩).r.cut _,fun q => ?_⟩,
    fun x => (p _ ⟨x,rfl⟩).b _⟩
  let H := fun a : N M => fun x : Real M => a = Cyl x k ∧ cutHas (J a (observes d x)) q
  have v : tapeSequence M H := fun i z =>
    (i.eq (cylD z (Num.const k))).and ((V.const _).mem (c i (observationV _ _ z)))
  have t (a : N M) : BTest M (H a) := by
    by_cases u : Level k a
    · exact ((test_mem (prefix_borel a)).conj (((p a u).tape d).r.has q)).of_iff (fun x => by
        rw [inputCell_spec,view_eq,canonical_word u,and_iff_right (show M.mem x.v (IU882.C M) from (M.power_spec _ _).mpr x.sub)]
        rfl)
    exact (test_const M False).of_iff fun x => iff_of_false id (fun y => u ⟨x,y.1⟩)
  apply BTest.borel
  apply (test_ex v t).of_iff
  intro x
  exact ⟨fun ⟨_,rfl,s⟩ => s,fun h => ⟨_,rfl,h⟩⟩

def posteriorPath (n j : N M) := alongHistory d (fun a => flipPosterior d n a j)

theorem posterior_path_code (n j : N M) : RailBank M (posteriorPath d n j) :=
  along_code d (J:=fun a => flipPosterior d n a j) (fun i v => flipPosteriorV d n i (Num.const j) v)

theorem posterior_path_unit (ad : AD M) (n j k : N M) : UnitRail M (posteriorPath d n j k) :=
  along_unit d (J:=fun a => flipPosterior d n a j)
    (fun i v => flipPosteriorV d n i (Num.const j) v) k (fun a _ => posterior_unit d ad n a j)

def missesOften (n j : N M) (q : QPos M) (x : Real M) :=
  M.mem x.v (indexClass d n j) ∧ cutHas (CutOne M) q ∧
    ∀ l : N M, ∃ k, l ≤ k ∧ ¬ cutHas (posteriorPath d n j k x) q

theorem misses_test (ad : AD M) (n j : N M) (q : QPos M) :
    BTest M (missesOften d n j q) := by
  have l : tapeSequence M (fun i x => ∃ k, i ≤ k ∧ ¬ cutHas (posteriorPath d n j k x) q) := by
    intro Γ A i y u v
    apply D.exN
    have k := Num.norm (V.last A)
    exact (u.up.le k).and ((V.const _).mem (posterior_path_code d n j k v.up)).neg
  apply (test_mem (index_borel d n j)).conj
  apply (test_const M _).conj
  apply test_all l
  intro i
  exact test_ex (J:=fun k x => i ≤ k ∧ ¬ cutHas (posteriorPath d n j k x) q)
    (fun k v => ((Num.const _).le k).and ((V.const _).mem (posterior_path_code d n j k v)).neg)
    (fun k => (test_const M _).conj ((posterior_path_unit d ad n j k).r.has q).neg)

theorem misses_null (ad : AD M) (n j : N M) (q : QPos M) :
    zeroEvent M d.μ (missesOften d n j q) := by
  have g := misses_test d ad n j q
  refine ⟨g.borel,?_⟩
  by_cases s : cutHas (CutOne M) q
  · apply envelope_zero ad d.m.1 g.borel (rationalCut_mem q)
      (fun h => qLt_irrefl q ((rationalCut_has _ _).mp (h _ s)))
    intro U u
    have c : tapeSequence M (lowInside d n j U q) := low_code d n j U q
    have e := low_test d ad n j U q
    have b := nameHit_borel d c e
    have y := actualBorel_open u.1
    have a := probability_mono d.m.1 b y (hit_low_sub d ad n j U q)
    refine subChain (probability_mono d.m.1 g.borel (borel_meet (index_borel d n j) b) ?_)
      (subChain (hit_low_bound d ad n j U q) (cut_left_scale_mono (rationalCut_mem q)
        (d.m.1.1.2 _ b) (d.m.1.1.2 _ y) a))
    intro t w
    obtain ⟨x,rfl⟩ := (IU882.C_spec _).mp (((actualBorel_spec _).mp g.borel).1 _ w)
    obtain ⟨z,_,f⟩ := (tapeSet_real g.code x).mp w
    obtain ⟨i,r⟩ := u.1.2 x (u.2 _ w)
    obtain ⟨k,l,v⟩ := f i
    refine (tapeMeet_spec _ _ _).mpr ⟨z,(nameHit_mem d c e x).mpr ⟨k,?_,v⟩⟩
    intro t p
    obtain ⟨w',a'⟩ := (inputCell_spec _ _).mp p
    obtain ⟨y',rfl⟩ := (IU882.C_spec _).mp w'
    rw [view_eq] at a'
    exact r y' ((agreeCyl a').mono l)
  have h : tapeSet M (missesOften d n j q) = M.empty := eqSub
    (fun t w => (s ((tapeSet_mem g.code t).mp w).2.2.1).elim) (subNil _)
  rw [h,d.m.1.2.1]

end IU881.Freeze
