import WordDistances1796

/-! On the separated group, representatives give a well-defined
additive homomorphism. Its ball preimages are exactly the original tests. -/
noncomputable section
namespace IU1796.WordHost
open Filter Topology EastonBV EastonBV.Name IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost IU1796.Selector IU1796.Groups
open ZeroQuot
universe u
variable {M : Hull.{u}} {G : Generic M C.{u}} {V : Field.{u}}

structure Classes (G : Generic M C.{u}) (V : Field.{u}) : Prop where
  rep : ∀ x : W.{u}, Own M x → In G x (tests V).carrier → ∃ w, Has M w ∧ Same G x (cls V w)
  ball : ∀ x : W.{u}, Own M x → ∀ i, Has M i →
    (In G x ((tests V).U i) ↔ ∃ w, Has M w ∧ G.holds (SectionHost.near V i w) ∧
      Same G x (cls V w))

theorem classes (V : Field.{u}) : ∀ᶠ M in club, ∀ G : Generic M C.{u}, Classes G V := by
  have r (x : W.{u}) := Truth.someS fun w => Truth.atom (beq x (cls V w))
  have b (x : W.{u}) (i : Label.{u}) := Truth.someS fun w =>
    (Truth.atom (SectionHost.near V i w)).and (Truth.atom (beq x (cls V w)))
  unfold Truth at r b
  filter_upwards [diagonal r,diagonal fun x => diagonalS (b x)] with M e k G
  refine ⟨fun x hx v => (e _ hx G).mp ?_,fun x hx i hi => k _ hx _ hi G⟩
  change G.holds (mem x (ZeroQuot.carrier V)) at v
  rw [ZeroQuot.carrier,coef] at v
  simpa only [top_inf_eq] using v

variable {h : Selector.Closed M} {k : ClosedWords M} {E : Type u} [NormedAddCommGroup E]
  [NormedSpace ℚ E] {π : Selector.carrier h →ₗ[ℚ] E} {d : Local M (tests V)}

theorem add_map (cl : Classes G V) (a : Local M (tests V)) (balls : ExactBalls G V k π) :
    ∃ j : Points G a →* Multiplicative E,
      (∀ x : Points G a, ∀ w, ∀ hw : Has M w, Same G x.raw (cls V w) →
        (j x).toAdd = π (liftWord k w hw)) ∧
      ∀ x : Points G a, ∀ i : Trace M Label.{u},
        x ∈ Points.U G a i ↔ ‖(j x).toAdd‖ < (eps (levels i.val)).val := by
  choose w hw u using fun x : Points G a => cl.rep _ x.owned x.full
  let j (x : Points G a) := π (liftWord k (w x) (hw x))
  have read (x : Points G a) (b : Free.{u}) (hb : Has M b) (s : Same G x.raw (cls V b)) :
      j x = π (liftWord k b hb) := same_norm balls (hw x) hb ((u x).symm.trans s)
  let f : Points G a →* Multiplicative E :=
    { toFun := fun x => Multiplicative.ofAdd (j x)
      map_one' := by
        have eq : liftWord (h := h) k 1 k.one = 0 := Subtype.ext words_one
        change j 1 = 0
        rw [read 1 1 k.one Points.unit,eq,map_zero]
      map_mul' := by
        intro x y
        have r : Same G (x*y).raw (cls V (w x * w y)) :=
          (Points.mul x y).trans (G.mono (mul_eq inf_le_left inf_le_right) (G.meet (u x) (u y)))
        change j (x*y) = j x + j y
        rw [read _ _ (k.mul _ _ (hw x) (hw y)) r,lift_mul _ _ (hw x) (hw y),map_add]
        }
  refine ⟨f,read,fun x i => ?_⟩
  change In G x.raw ((tests V).U i.val) ↔ ‖j x‖ < _
  rw [cl.ball _ x.owned _ i.property]
  constructor
  · rintro ⟨b,hb,t,s⟩
    rw [read _ _ hb s]
    exact (balls _ hb _).mp t
  · exact fun t => ⟨_,hw x,(balls _ (hw x) _).mpr t,u x⟩

omit [NormedSpace ℚ E] in
theorem embedding (k : ClosedWords M) (s : Base G d)
    (j : Points G d →* Multiplicative E)
    (b : ∀ x : Points G d, ∀ i : Trace M Label.{u},
        x ∈ Points.U G d i ↔ ‖(j x).toAdd‖ < (eps (levels i.val)).val) :
    letI := s.basis.topology
    IsEmbedding j := by
  let _ := s.basis.topology
  let _ := s.basis.isTopologicalGroup
  let _ := s.separated
  have u : IsInducing j := by
    apply IsTopologicalGroup.isInducing_iff_nhds_one.mpr
    have v : (𝓝 (1 : Multiplicative E)).HasBasis (fun ε : ℝ => 0 < ε)
        (fun ε => {x | ‖x.toAdd‖ < ε}) := by
      change (𝓝 (0 : E)).HasBasis _ (fun ε => {x | ‖x‖ < ε})
      have eq : (fun ε => {x : E | ‖x‖ < ε}) = Metric.ball (0 : E) := by
        funext ε; ext x; simp only [Metric.mem_ball,dist_zero_right,Set.mem_ofPred_eq]
      rw [eq]
      exact Metric.nhds_basis_ball
    apply s.basis_at.ext (v.comap j)
    · exact fun i _ => ⟨_,(eps (levels i.val)).property,fun x hx => (b x i).mpr hx⟩
    · intro ε he
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
      let i : Trace M Label.{u} := ⟨_,k.seq n⟩
      refine ⟨i,trivial,fun x hx => ((b x i).mp hx).trans ?_⟩
      change (eps (levels (ZeroQuot.seq n))).val < ε
      rw [ZeroQuot.seq,(levels_onto n).choose_spec]
      exact hn
  exact ⟨u,u.injective⟩

end IU1796.WordHost
