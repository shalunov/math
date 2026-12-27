import CompactModel224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
variable {E o y F : M.obj}
open IU224 (Action Preserves Layout UF Witness orbits out)
variable {i j t v s w p q h B C : M.obj}

def ProbeMark (M : Model.{u}) (I G a f s t r : M.obj) :=
  ∃ y, M.mem y (out M I G a f t r) ∧ ∀ j d, M.atPair s j d → mark M I a r y j = d

def Aligned (M : Model.{u}) (I a J p r y : M.obj) :=
  ∀ j, M.mem j J → mark M I a r y j = read M p j

def Seen (M : Model.{u}) (I G a f J t r : M.obj) :=
  ∀ s, M.mem s (heads M (IU224.Cross M J (heads M I))) →
    (ProbeMark M I G a f s t r ↔ Typical M I (ProbeMark M I G a f s t))

theorem probe_markD {s t r : Γ → M.obj} (u : V A s) (v : V A t) (w : V A r) :
    D A (fun x => ProbeMark M I G a f (s x) (t x) (r x)) := by
  apply D.ex
  apply D.and
  · exact (V.last _).mem ((V.const f).rd (v.up.ord (IU224.orbitV I G (IU224.drawV I a w.up))))
  unfold Sets.atPair mark
  repeat' first | with_reducible apply d_support | fc1
  all_goals place224

theorem flip_mark (j y : M.obj) (g : FlipPair M I r w) :
    mark M I a r y j = mark M I a w y j := by
  apply exact_unique (support_spec _ _ _ _ _)
  intro i
  rw [mark,support_spec]
  apply and_congr_right
  intro hi
  have l := congrArg (fun t => read M t i) (flip_draw g a)
  simp only [array_read (drawn _ _ _ _) hi] at l
  obtain ⟨x,z⟩ := (degree_eq _ _).mp l
  exact ⟨fun ⟨d,e,p⟩ => ⟨d,e,x.trans p⟩,fun ⟨d,e,p⟩ => ⟨d,e,z.trans p⟩⟩

theorem flip_out (ha : IU222FO.Rows M I a) (hr : IU222FO.Rows M I r) (hw : IU222FO.Rows M I w)
    (g : FlipPair M I r w) (G f t : M.obj) :
    out M I G a f t r = out M I G a f t w := by
  rw [out,out,sameDraw ha hr,sameDraw ha hw,flip_draw g]

theorem seen (m : FairFacts M) (ci : CountableIn M I) (cj : CountableIn M J)
    (ha : IU222FO.Rows M I a) (G f t : M.obj) : Typical M I (Seen M I G a f J t) := by
  apply row_decisions m ci (heads_countable (cross_count cj (heads_countable ci)))
    (P:=fun s r => ProbeMark M I G a f s t r)
    (probe_markD (V.root M).up (V.const _) (V.last _))
  intro s r w hr hw g
  unfold ProbeMark
  simp only [flip_out ha hr hw g,flip_mark (a:=a) _ _ g]

theorem orbit_move (act : Action M J H) (ho : M.mem o (orbits M J H)) (hy : M.mem y o)
    (hh : M.mem h H) : M.mem (IU224.along M J h y) o := by
  have a := ((IU224.rep_iff act ho _).mp hy).1
  have b := IU224.along_maps (fun _ z => z) (act.maps _ hh) a
  apply (IU224.rep_iff act ho _).mpr
  refine ⟨b,?_⟩
  rw [← ((IU224.rep_iff act ho _).mp hy).2,IU224.orbit_eq act a]
  exact ⟨h,hh,fun _ j => (IU224.along_read _ _ j).symm⟩

theorem orbit_compare (act : Action M J H) (ho : M.mem o (orbits M J H)) (hy : M.mem y o)
    (hw : M.mem w o) : IU224.same M J H y w :=
  (IU224.orbit_eq act ((IU224.rep_iff act ho _).mp hw).1).mp
    (((IU224.rep_iff act ho _).mp hy).2.trans ((IU224.rep_iff act ho _).mp hw).2.symm)

theorem normalize (act : Action M J H) (compact : CompactOn M J H)
    (ho : M.mem o (orbits M J H)) (p : M.obj)
    (local₀ : ∀ F, Head M J F → ∃ y, M.mem y o ∧
      ∀ j, M.mem j F → mark M I a r y j = read M p j) :
    ∃ y, M.mem y o ∧ Aligned M I a J p r y := by
  obtain ⟨x,hx,u⟩ := (IU224.orbits_mem _ _ _).mp ho
  have x₀ := (IU224.rep_iff act ho x).mpr ⟨hx,u.symm⟩
  let q := array M J (mark M I a r x)
  have eq (j) (hj : M.mem j J) : read M q j = mark M I a r x j :=
    array_read (array_spec (d_support (V.const _) (V.const _) (V.const _)
      ((V.const x).rd (V.root _)))) hj
  have cmp : IU224.same M J H p q := by
    apply compact_align compact
    intro F hF
    obtain ⟨y,hy,k⟩ := local₀ _ hF
    obtain ⟨h,hh,d⟩ := orbit_compare act ho hy x₀
    refine ⟨h,hh,fun j hj => ?_⟩
    rw [eq _ ((act.maps _ hh).1 j (hF.1 _ hj)),← k _ hj,mark,mark,d _ (hF.1 _ hj)]
  obtain ⟨h,hh,e⟩ := cmp
  refine ⟨_,orbit_move act ho x₀ hh,fun j hj => ?_⟩
  rw [mark,IU224.along_read _ _ hj,← e j hj,eq _ ((act.maps _ hh).1 j hj)]
  rfl

end Joined224
