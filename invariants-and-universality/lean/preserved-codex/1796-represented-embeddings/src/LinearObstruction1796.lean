import WorldLists1796

/-! The additive obstruction for maps linear over the cut field.
A countable choice of lower rational exponents suffices for the entire
range p > 2 in the quotient, even when p was not in the ground fragment. -/
noncomputable section
namespace IU1796.Groups
open Cardinal Filter Topology EastonBV EastonBV.Name IU1631 IU1632 IU1794.Extension
open FixedCardinal FixedCardinal.SectionHost Points
universe u v
variable {M : Hull.{u}} {G : Generic M C.{u}} {A D : WTests.{u}} {a : Local M A} {d : Local M D}
  {F : Subfield ℝ}

theorem clarkson_mono {a b c d q p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hq : 0 < q) (hp : q ≤ p)
    (e : a ^ q + b ^ q ≤ (c ^ q + d ^ q) / 2) :
    a ^ p + b ^ p ≤ (c ^ p + d ^ p) / 2 := by
  let r := p / q
  have hr : 1 ≤ r := (one_le_div hq).mpr hp
  have eq : p = q * r := (mul_div_cancel₀ p hq.ne').symm
  have ac := Real.rpow_nonneg ha q
  have bc := Real.rpow_nonneg hb q
  have cc := Real.rpow_nonneg hc q
  have dc := Real.rpow_nonneg hd q
  rw [eq,Real.rpow_mul ha,Real.rpow_mul hb,Real.rpow_mul hc,Real.rpow_mul hd]
  refine (Real.add_rpow_le_rpow_add ac bc hr).trans
    ((Real.rpow_le_rpow (add_nonneg ac bc) e (zero_le_one.trans hr)).trans ?_)
  have z := (convexOn_rpow hr).2 (show c ^ q ∈ Set.Ici (0:ℝ) from cc)
    (show d ^ q ∈ Set.Ici (0:ℝ) from dc)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at z
  convert z using 2 <;> ring

theorem presents_mono {q p : ℝ} (hq : 2 < q) (hp : q ≤ p) {A : WTests.{u}}
    (e : Presents q A) : Presents p A := by
  obtain ⟨V,⟨l,g⟩,eq⟩ := e
  refine ⟨V,⟨l,fun z => ?_⟩,eq⟩
  obtain ⟨s,sz,c,u⟩ := g z
  exact ⟨s,sz,fun x y => clarkson_mono (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (by linarith : 0 < q) hp (c x y),u⟩

/-- The additive identifications refer to the displayed groups on World.
The final graph condition asks for a set of pairs representing the map. -/
def LinearGraph (F : Subfield ℝ) (s : Base G a) (t : Base G d) : Prop :=
  letI := s.basis.topology
  letI := t.basis.topology
  ∃ (X Y : Type v) (_ : NormedAddCommGroup X) (_ : NormedAddCommGroup Y)
    (_ : NormedSpace F X) (_ : NormedSpace F Y)
    (u : Points G a ≃ₜ* Multiplicative X) (v : Multiplicative Y ≃ₜ* Points G d)
    (S : Submodule F Y) (e : X ≃L[F] S) (L : W.{u}), Own M L ∧
      ∀ x : Points G a, ∀ y : Points G d, In G (pair x.raw y.raw) L ↔
        v (Multiplicative.ofAdd (e (u x).toAdd).val) = y

theorem restrict_linear (s : Base G a) (t : Base G d) (g : LinearGraph.{u,v} F s t) :
    Named s t := by
  let _ := s.basis.topology
  let _ := t.basis.topology
  obtain ⟨X,Y,_,_,_,_,u,v,S,e,L,hL,read⟩ := g
  let f : X →+ Y := S.subtype.toAddMonoidHom.comp e.toLinearEquiv.toLinearMap.toAddMonoidHom
  let m : Multiplicative X →* Multiplicative Y := AddMonoidHom.toMultiplicative f
  have h : IsEmbedding m := by
    have k : IsEmbedding (Subtype.val : S → Y) := IsEmbedding.subtypeVal
    exact k.comp e.toHomeomorph.isEmbedding
  exact ⟨v.toMulEquiv.toMonoidHom.comp (m.comp u.toMulEquiv.toMonoidHom),
    v.toHomeomorph.isEmbedding.comp (h.comp u.toHomeomorph.isEmbedding),L,hL,read⟩

def Excludes (G : Generic M C.{u}) (F : Subfield ℝ) (p : F) : Prop :=
  ∀ j : Color (2 ^ K.{u}), Has M j → ∀ L : W.{u}, Own M L →
    ∃ A, Own M A ∧ Presents p.val A ∧ Interpreted G A ∧
      ∀ i : j.toOrd.val.ToType, Has M i → ∀ D, Own M D → Same G (Raw.read L i) (pack D) →
        ∀ (a : Local M A) (d : Local M D) (s : Base G a) (t : Base G d), ¬LinearGraph.{u,v} F s t

theorem excludes (h : GCH.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M C.{u}, ∀ F : Subfield ℝ, ∀ p : F, 2 < p →
      Excludes.{u,v} G F p := by
  have qmin (q : ℚ) : ∀ᶠ M in club, (2 : ℝ) < q → ∀ G : Generic M C.{u},
      Minimum G (Presents q) := by
    by_cases e : (2 : ℝ) < q
    · have g := (ground_and_named h).2.2.2.2.2.2 q e
      have b (A : WTests.{u}) (p : Presents q A) : Based A := by
        obtain ⟨V,_,rfl⟩ := p
        exact (ZeroQuot.base V).1
      exact (minimum h g b).mono fun _ m _ => m
    · exact Eventually.of_forall fun _ p => (e p).elim
  filter_upwards [countably qmin] with M m G F p hp j hj L hl
  have pe : (2:ℝ) < p.val := (two_coe F).symm.trans_lt hp
  obtain ⟨q,hq,hp'⟩ := exists_rat_btwn pe
  obtain ⟨A,ha,pa,g,miss⟩ := ((m q hq G).2 j hj L hl).1
  exact ⟨A,ha,presents_mono hq hp'.le pa,g,fun i hi D hd e a d s t z =>
    miss i hi D hd e ⟨a,s,d,t,restrict_linear s t z⟩⟩

end IU1796.Groups
