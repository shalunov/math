import DyadicUnion

/-! Intersections for the existing Full, Mass, AE and ArrayData.Meet predicates. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model) {I g Y W A B D q a : V}

/-- The actual intersection is formed by separation. Functionality of g
makes the two successful outcomes the same member of the target. -/
theorem full_intersection (sub : M.Sub I M.N) (fg : M.IsFun g (h.space I h.tape) Y)
    (ha : M.Full I (h.space I h.tape) g A) (hb : M.Full I (h.space I h.tape) g B) :
    ∃ C, M.Full I (h.space I h.tape) g C ∧ ∀ d, M.E d C ↔ M.E d A ∧ M.E d B := by
  obtain ⟨C,e⟩ := h.sep A (fun d => M.E d B) (by zf_form)
  refine ⟨C,?_,e⟩
  intro k hk
  obtain ⟨U,cu,au⟩ := ha _ (h.ind.2 _ hk)
  obtain ⟨V',cv,bv⟩ := hb _ (h.ind.2 _ hk)
  obtain ⟨O,co,un⟩ := h.costCover_union sub hk cu cv
  refine ⟨O,co,?_⟩
  intro z hz
  rcases au z hz with ⟨d,gd,da⟩|zu
  · rcases bv z hz with ⟨d',gd',db⟩|zv
    · obtain rfl := h.app_unique fg gd gd'
      exact .inl ⟨d,gd,(e _).mpr ⟨da,db⟩⟩
    · exact .inr ((un z).mpr (.inr zv))
  · exact .inr ((un z).mpr (.inl zu))

theorem law_meet (sub : M.Sub I M.N) (fg : M.IsFun g (h.space I h.tape) Y)
    (law : M.LawCode I (h.space I h.tape) g Y W) (ha : M.E A W) (hb : M.E B W) :
    ∃ C, M.E C W ∧ ∀ d, M.E d C ↔ M.E d A ∧ M.E d B := by
  obtain ⟨sa,fa⟩ := (law A).mp ha
  obtain ⟨C,fc,ec⟩ := h.full_intersection sub fg fa ((law B).mp hb).2
  exact ⟨C,(law C).mpr ⟨fun d hd => sa d ((ec d).mp hd).1,fc⟩,ec⟩

/-- The exact field split out by Proper872. -/
theorem ArrayData.meet {h : M.Model} (X : h.ArrayData D q I a) : X.Meet :=
  fun _ _ hx hy => h.law_meet X.subset X.draws X.full hx hy

theorem law_mass_meet (sub : M.Sub I M.N) (fg : M.IsFun g (h.space I h.tape) Y)
    (law : M.LawCode I (h.space I h.tape) g Y W) {p r : M.El Y → Prop}
    (u : M.Mass Y W p) (v : M.Mass Y W r) : M.Mass Y W (fun y => p y ∧ r y) := by
  obtain ⟨X,hx,ex⟩ := u
  obtain ⟨Y',hy,ey⟩ := v
  obtain ⟨Z,hz,ez⟩ := h.law_meet sub fg law hx hy
  exact ⟨Z,hz,((law _).mp hz).1,fun y => (ez _).trans (and_congr (ex.2 y) (ey.2 y))⟩

theorem ae_meet (sub : M.Sub I M.N) {p r : M.El (h.space I h.tape) → Prop}
    (u : M.AE I (h.space I h.tape) p) (v : M.AE I (h.space I h.tape) r) :
    M.AE I (h.space I h.tape) (fun z => p z ∧ r z) := by
  intro k hk
  obtain ⟨A,ca,ea⟩ := u _ (h.ind.2 _ hk)
  obtain ⟨B,cb,eb⟩ := v _ (h.ind.2 _ hk)
  obtain ⟨O,co,un⟩ := h.costCover_union sub hk ca cb
  refine ⟨O,co,?_⟩
  intro z
  rcases ea z with a|a
  · exact (eb z).imp (fun b => ⟨a,b⟩) (fun b => (un _).mpr (.inr b))
  · exact .inr ((un _).mpr (.inl a))

/-- Simultaneous AE for one internal graph of open witnesses at each
precision. There is no external sequence of choices in this hypothesis. -/
theorem ae_coded_covers (sub : M.Sub I M.N)
    {p : M.El (h.space I h.tape) → M.El M.N → Prop}
    (witnesses : ∀ k, M.E k M.N → ∃ f, M.IsFun f M.N (M.pow (h.space I h.tape)) ∧
      ∀ n U j, ∀ hn : M.E n M.N, M.App f n U → M.AddTrace k n j →
        M.CostCover I (h.space I h.tape) (M.succ j) U ∧
        ∀ z, p z ⟨n,hn⟩ ∨ M.E z.val U) :
    M.AE I (h.space I h.tape) (fun z => ∀ n, p z n) := by
  intro k hk
  obtain ⟨f,ff,ef⟩ := witnesses k hk
  obtain ⟨O,co,un⟩ := h.costCover_countable_union sub hk ff
    (fun n U j hn nu e => (ef n U j hn nu e).1)
  refine ⟨O,co,?_⟩
  intro z
  by_cases bad : M.E z.val O
  · exact .inr bad
  left
  rintro ⟨n,hn⟩
  obtain ⟨U,_,nu,_⟩ := ff.2 _ hn
  obtain ⟨j,_,e,_⟩ := h.add_total hk hn
  exact ((ef n U j hn nu e).2 z).resolve_right
    (fun zu => bad ((un _).mpr ⟨n,U,hn,nu,zu⟩))

end IU872.ZF.Ops.Model
