import IUActualSurvivalSeparate
import IUActualSurvivalClosure
import IUActualSurvivalLift

/-! Replacement via bounded names and a single reflected elementary cut.
All witnesses for the domain can be found in a set of the extension. -/
noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

variable {I : Type} {W : Arena.{u}} {Y : ZFSet.{u}}

theorem extension_cut_mem (P : InternalForcing W.X) (S : Schemes W)
    {G : Set P.Conditions} (hg : Generic P G)
    (tr : Y.IsTransitive) (hc : P.carrier ∈ Y) (ho : P.orderCode ∈ Y)
    (hY : Y ∈ W.X) :
    extension (restrict P tr hc ho) G ∈ extension P G := by
  refine namedSubset P S G hY (I := Fin 1) (fun U w x _ => Name U.X (w 0).val x)
    (DP.name (DF.var (I := Fin 1 ⊕ Fin 2) (.inl 0)) (DF.var (I := Fin 1 ⊕ Fin 2) (.inr 0)))
    ![⟨_,P.carrier_mem⟩] (fun _ _ _ h => name_sound P h) _ ?_
  intro t
  rw [restrict_mem_iff P tr hc ho G]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [← name_iff P S S.check (W.tr.mem_trans hx hY)]
  obtain ⟨p,hp⟩ := hg.nonempty
  exact ⟨fun h => ⟨p,hp,h⟩,fun ⟨_,_,h⟩ => h⟩

variable {F : ∀ U : Arena.{u}, Val I U → ZFSet.{u} → ZFSet.{u} → Prop}

theorem DP.rangeTest
    (h : DP (I := I ⊕ Fin 2) (fun U v => F U (v ∘ Sum.inl)
      (v (.inr 0)).val (v (.inr 1)).val)) :
    DP (I := (I ⊕ Fin 1) ⊕ Fin 1) (fun U v =>
      ∃ x ∈ (v (.inl (.inr 0))).val, F U (v ∘ Sum.inl ∘ Sum.inl) x (v (.inr 0)).val) := by
  apply DP.bex (DF.var (I := (I ⊕ Fin 1) ⊕ Fin 1) (.inl (.inr 0)))
  let ρ : I ⊕ Fin 2 → ((I ⊕ Fin 1) ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (fun j => .inl (.inl (.inl j))) ![.inr 0,.inl (.inr 0)]
  exact h.re ρ

/-- Reflect each witness into the same cut, with the individual domain
element and all free parameters still fixed. -/
theorem reflect_value [Finite I]
    (dp : DP (I := I ⊕ Fin 2) (fun U v =>
      F U (v ∘ Sum.inl) (v (.inr 0)).val (v (.inr 1)).val))
    (e : Elementary W.A Y W.A W.X)
    (v : Val I W) (hv : ∀ i, (v i).val ∈ Y)
    {x y : ZFSet.{u}} (hx : x ∈ Y) (hy : y ∈ W.X) (t : F W v x y) :
    ∃ z ∈ Y, F W v x z := by
  let := Fintype.ofFinite I
  let := structureOn W.A W.X
  obtain ⟨φ,spec⟩ := dp
  let ρ : I ⊕ Fin 2 → (I ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (fun i => .inl (.inl i)) ![.inl (.inr 0),.inr 0]
  let u : I ⊕ Fin 1 → ↥Y := Sum.elim (fun i => ⟨_,hv i⟩) (fun _ => ⟨x,hx⟩)
  have test (z : W.X) : (φ.relabel ρ).Realize
      (Sum.elim (inclusion e.choose ∘ u) (fun _ => z)) ↔ F W v x z.val := by
    rw [Formula.realize_relabel,spec W]
    rfl
  obtain ⟨z,hz⟩ := witnesses_of_elementary e.choose e (φ.relabel ρ) u ⟨y,hy⟩
    ((test _).mpr t)
  exact ⟨z.val,z.prop,(test _).mp hz⟩

variable {level : ZFSet.{u} → Ordinal.{u} → ZFSet.{u}}
  (H : LevelObservation level) (B : ZFSet.{u}) {θ : Ordinal.{u}}
  (hθ : Order.IsSuccLimit θ)
  (cuts : ∀ a < θ, ∃ c < θ, a < c ∧ Elementary B (level B c) B (level B θ))
  (P : InternalForcing (level B θ)) {G : Set P.Conditions}
  (hg : Generic P G) {R : ZFSet.{u}} (hR : R ∈ level B θ)

include H hθ cuts hg hR in
theorem bounded_extension_cut [Finite I] (d : extension P G) (v : I → ↥(extension P G)) :
    ∃ Z ∈ extension P G, Z.IsTransitive ∧ d.val ∈ Z ∧ (∀ i, (v i).val ∈ Z) ∧
      Elementary (val P G R) Z (val P G R) (extension P G) := by
  let := Fintype.ofFinite I
  let e := Fintype.equivFin I
  obtain ⟨τ,hτ,hn,hd⟩ := (mem_extension P G _).mp d.prop
  have names (j : I) : ∃ σ ∈ level B θ, HereditaryName P σ ∧ (v j).val = val P G σ :=
    (mem_extension P G _).mp (v j).prop
  let q : Fin (Fintype.card I) → ↥(level B θ) :=
    fun j => ⟨_,(names (e.symm j)).choose_spec.1⟩
  let w : Fin (Fintype.card I+3) → ↥(level B θ) :=
    Fin.cons ⟨_,P.carrier_mem⟩ (Fin.cons ⟨_,P.order_mem⟩ (Fin.cons ⟨_,hR⟩ q))
  obtain ⟨i,hi,ht,hw,el⟩ := parameters_below H B hθ cuts ⟨τ,hτ⟩ w
  have hc : P.carrier ∈ level B i := hw 0
  have ho : P.orderCode ∈ level B i := hw (Fin.succ 0)
  have hr : R ∈ level B i := hw (Fin.succ (Fin.succ 0))
  have tr := H.transitive B i
  let S := groundSchemes H B hθ cuts
  have hz := extension_cut_mem P S hg tr hc ho (H.mem_of_lt B hi)
  refine ⟨_,hz,fun _ h _ t => extension_transitive _ _ h t,
    (restrict_mem_iff P tr hc ho G _).mpr ⟨τ,ht,hn,hd⟩,?_,
    lift_elementary P S hg tr hc ho hr el⟩
  intro j
  have h := hw (e j).succ.succ.succ
  simp only [w, Fin.cons_succ, q, Equiv.symm_apply_apply] at h
  exact (restrict_mem_iff P tr hc ho G _).mpr
    ⟨(names j).choose,h,(names j).choose_spec.2⟩

include hR in
theorem extensionSchemes :
    Schemes (extensionArena (W := groundArena H B hθ) P (groundSchemes H B hθ cuts) hg R) := by
  let S := groundSchemes H B hθ cuts
  let U := extensionArena P S hg R
  constructor
  · intro J _ R' dp v d hd
    exact extensionSeparate P S hg hR R' dp v hd
  · intro J _ R' dp v d hd total
    let := Fintype.ofFinite J
    obtain ⟨Z,hz,tr,hD,hv,e⟩ := bounded_extension_cut H B hθ cuts P hg hR ⟨d,hd⟩ v
    let T (V : Arena.{u}) (w : Val (J ⊕ Fin 1) V) (y : ZFSet.{u}) :=
      ∃ x ∈ (w (.inr 0)).val, R' V (w ∘ Sum.inl) x y
    obtain ⟨s,hs,read⟩ := extensionSeparate P S hg hR T (DP.rangeTest (F := R') dp)
      (Sum.elim v (fun _ => ⟨d,hd⟩)) hz
    refine ⟨s,hs,fun y hy => ?_⟩
    refine (read y hy).trans ⟨And.right, fun h => ⟨?_,h⟩⟩
    obtain ⟨x,hx,t⟩ := h
    obtain ⟨z,hz',t'⟩ := reflect_value (W := U) (F := R') dp e v hv
      (tr.mem_trans hx hD) hy t
    obtain ⟨_,_,_,uniq⟩ := total x hx
    rwa [(uniq y hy t).trans (uniq z (e.choose hz') t').symm]

end IU.CardinalFoundation.Survival
