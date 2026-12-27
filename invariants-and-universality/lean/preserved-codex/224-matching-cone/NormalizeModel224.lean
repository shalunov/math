import Pattern224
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

def ProperPattern (M : Model.{u}) (I a J b p : M.obj) :=
  ∀ j, M.mem j J → Head M I (read M p j) ∧
    (∀ k, M.mem k J → j ≠ k → ∀ i, M.mem i (read M p j) → ¬ M.mem i (read M p k)) ∧
    ∀ i, M.mem i (read M p j) → Common M b j (IU222FO.row M a i)

theorem make_pattern (hy : Marked M I a J b r y) :
    ∃ p, ProperPattern M I a J b p ∧ Aligned M I a J p r y := by
  let p := array M J (mark M I a r y)
  have v : Aligned M I a J p r y := fun j hj =>
    (array_read (array_spec (d_support (V.const _) (V.const _) (V.const _)
      ((V.const y).rd (V.root _)))) hj).symm
  refine ⟨p,fun j hj => ?_,v⟩
  rw [← v _ hj]
  exact ⟨(hy.2 j hj).1,fun k hk ne => by rw [← v _ hk]; exact ((hy.1 j hj).1 k hk ne).2,
    (hy.1 j hj).2⟩

def Normal (M : Model.{u}) (I G a f J b p t O r : M.obj) :=
  (∃ y, M.mem y (out M I G a f t r) ∧ Aligned M I a J p r y) ∧
  ∀ y, M.mem y (out M I G a f t r) → Marked M I a J b r y ∧
    ∀ j, M.mem j J → mark M I a r y j = M.empty → M.mem (read M y j) (read M O j)

theorem large_point (u : UF M T U) (c : M.mem C U) : ∃ t, M.mem t C :=
  byContradiction fun no => u.proper (u.up C M.empty c (fun t ht => (no ⟨t,ht⟩).elim)
    (fun _ h => (M.empty_spec _ h).elim))

theorem normalized (ad : AD M) (z : ZeroOne M) (decomp : Unordered M)
    (ci : CountableIn M I) (cj : CountableIn M J)
    (li : Layout M I e) (lj : Layout M J d) (u : UF M T U)
    (ha : IU222FO.Rows M I a) (hb : IU222FO.Rows M J b)
    (act : Action M J H) (p₀ : Preserves M J H b) (compact : CompactOn M J H)
    (hf : M.mem f (Witness M I G J H T)) (ex : IU224.Exact M I G a e J H b d T U f) :
    ∃ p C, ProperPattern M I a J b p ∧ M.mem C U ∧ M.sub C T ∧ ∀ t, M.mem t C →
      ∃ O, (∀ j, M.mem j J → FiniteIn M (read M O j)) ∧
        Typical M I (Normal M I G a f J b p t O) := by
  have m := fair ad z
  obtain ⟨D,hD,sd,l⟩ := marked_output ad z decomp ci cj li lj u ha hb act p₀
    (compact_orbits act compact) hf ex
  obtain ⟨B,hB,g⟩ := outer_decisions ad u (heads_countable (cross_count cj (heads_countable ci)))
    (P:=fun s t => Typical M I (ProbeMark M I G a f s t))
    (d_typical (V.const _) (probe_markD (V.root M).up.up (V.last _).up (V.last _)))
  have hC := u.meet _ _ hD hB
  have both (t) := IU224.on_iff D ((V.root M).mem (V.const B)) t
  obtain ⟨t,ht⟩ := large_point u hC
  obtain ⟨ht₁,ht₂⟩ := (both _).mp ht
  obtain ⟨_,_,marked⟩ := l _ ht₁
  obtain ⟨r,hr,all,at₀⟩ := realize m ci (typical_pair marked (seen m ci cj ha G f t))
  have ho := out_valid ha hf (sd _ ht₁) hr
  obtain ⟨y,dy,k⟩ := (IU224.orbits_mem _ _ _).mp ho
  have hy := (IU224.rep_iff act ho y).mpr ⟨dy,k.symm⟩
  obtain ⟨p,pr,al⟩ := make_pattern (all _ hy).1
  refine ⟨p,_,pr,hC,u.sub _ hC,fun v hv => ?_⟩
  obtain ⟨hv₁,hv₂⟩ := (both _).mp hv
  obtain ⟨O,hO,n⟩ := l _ hv₁
  refine ⟨O,hO,(typical_pair n (seen m ci cj ha G f v)).imp ?_⟩
  rintro w hw ⟨marks₀,z₀⟩
  refine ⟨normalize act compact (out_valid ha hf (sd _ hv₁) hw) p ?_,marks₀⟩
  intro F hF
  let s := IU224.restrict M F p
  have ds := (V.const p).rd (V.root M)
  have hs : M.mem s (heads M (IU224.Cross M J (heads M I))) := by
    apply (head_spec _ _ _).mpr
    refine ⟨?_,fin_image hF.2 ((V.root M).ord ds) (IU224.graph_iff F ds)⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := (IU224.graph_iff F ds x).mp hx
    exact (IU224.cross_mem _ _ _ _).mpr ⟨hF.1 j hj,(head_spec _ _ _).mpr (pr j (hF.1 j hj)).1⟩
  have q : ProbeMark M I G a f s t r := by
    refine ⟨y,hy,fun j d a => ?_⟩
    obtain ⟨x,hx,e⟩ := (IU224.graph_iff F ds _).mp a
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) e
    exact al j (hF.1 _ hx)
  obtain ⟨x,hx,e⟩ := (z₀ s hs).mpr ((g _ ht₂ _ hv₂ s hs).mp ((at₀ s hs).mp q))
  exact ⟨x,hx,fun j hj => e _ _ ((IU224.graph_iff F ds _).mpr ⟨j,hj,rfl⟩)⟩

end Joined224
