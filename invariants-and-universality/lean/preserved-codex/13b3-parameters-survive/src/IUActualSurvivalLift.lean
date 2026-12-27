import IUActualSurvivalTruth
import IUActualSurvivalWitness
import IUActualSurvivalRestriction

/-! Lift an actual elementary cut through the original generic filter.
The forcing test is interpreted exclusively in the larger ground. The
witness name is reflected with the deciding condition held fixed. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark IUActualGroundForcing
universe u

variable {W : Arena.{u}} {Y B R : ZFSet.{u}} {I : Type}

/-- Keep the free name tuple, carrier, order, predicate name, and condition
in the parameter slots, reserving the last slot for the witness name. -/
theorem DP.witnessName (φ : language.Formula (I ⊕ Fin 1)) :
    DP.{u} (I := (I ⊕ Fin 4) ⊕ Fin 1) (fun U v =>
      Name U.X (v (.inl (.inr 0))).val (v (.inr 0)).val ∧
      Survival.force U.X (v (.inl (.inr 0))).val (v (.inl (.inr 1))).val
        (v (.inl (.inr 2))).val
        (Sum.elim (fun i => (v (.inl (.inl i))).val) (fun _ => (v (.inr 0)).val))
        φ Fin.elim0 (v (.inl (.inr 3))).val) := by
  have a (i) := DF.var.{u} (I := (I ⊕ Fin 4) ⊕ Fin 1) (.inl (.inr i))
  have t := DF.var.{u} (I := (I ⊕ Fin 4) ⊕ Fin 1) (.inr 0)
  refine (DP.name (a 0) t).and ?_
  refine DP.force (v := fun _ v =>
    Sum.elim (fun i => (v (.inl (.inl i))).val) (fun _ => (v (.inr 0)).val))
    (b := fun _ _ => Fin.elim0) φ (a 0) (a 1) (a 2) ?_ (fun i => i.elim0) (a 3)
  rintro (i | j)
  · exact DF.var (I := (I ⊕ Fin 4) ⊕ Fin 1) (.inl (.inl i))
  · exact t

/-- No generic parameter occurs in this reflection. Every condition
belongs to the cut because its whole carrier belongs there. -/
theorem reflect_forced_witness (P : InternalForcing W.X) (S : Schemes W)
    (tr : Y.IsTransitive) (hc : P.carrier ∈ Y) (ho : P.orderCode ∈ Y) (hR : R ∈ Y)
    (e : Elementary B Y W.A W.X) [Finite I] (φ : language.Formula (I ⊕ Fin 1))
    (a : I → ↥Y) (p : P.Conditions) {τ : ZFSet.{u}}
    (ht : τ ∈ W.X) (hn : HereditaryName P τ)
    (hf : force W.X P.carrier P.orderCode R
      (Sum.elim (fun i => (a i).val) (fun _ => τ)) φ Fin.elim0 p.val) :
    ∃ σ ∈ Y, HereditaryName P σ ∧ force W.X P.carrier P.orderCode R
      (Sum.elim (fun i => (a i).val) (fun _ => σ)) φ Fin.elim0 p.val := by
  let := Fintype.ofFinite I
  let v : I ⊕ Fin 4 → ↥Y :=
    Sum.elim a ![⟨_,hc⟩, ⟨_,ho⟩, ⟨_,hR⟩, ⟨_,tr.mem_trans p.prop hc⟩]
  have sub := e.choose
  obtain ⟨ψ, spec⟩ := DP.witnessName.{u} φ
  have step (x : W.X) :
      @Formula.Realize language _ (structureOn W.A W.X) _ ψ
        (Sum.elim (inclusion sub ∘ v) (fun _ => x)) ↔
      HereditaryName P x.val ∧ force W.X P.carrier P.orderCode R
        (Sum.elim (fun i => (a i).val) (fun _ => x.val)) φ Fin.elim0 p.val := by
    rw [spec W, ← name_iff P S S.check x.prop]
    rfl
  obtain ⟨y, hy⟩ := witnesses_of_elementary sub e ψ v ⟨τ,ht⟩ ((step _).mpr ⟨hn,hf⟩)
  exact ⟨y.val, y.prop, (step _).mp hy⟩

/-- Tarski–Vaught on the literal inclusions of extensions. For a true
instance at an upper witness, pick a condition in G once. The reflected
name is forced by that same condition, so its evaluation still works. -/
theorem lift_elementary (P : InternalForcing W.X) (S : Schemes W)
    {G : Set P.Conditions} (hg : Generic P G)
    (tr : Y.IsTransitive) (hc : P.carrier ∈ Y) (ho : P.orderCode ∈ Y) (hR : R ∈ Y)
    (e : Elementary B Y W.A W.X) :
    Elementary (val P G R) (extension (restrict P tr hc ho) G)
      (val P G R) (extension P G) := by
  have sub := e.choose
  have subG := restrict_extension P tr hc ho G sub
  apply elementary_of_witnesses subG
  intro J _ φ v x hx
  let := Fintype.ofFinite J
  have names (j : J) : ∃ σ ∈ Y, HereditaryName P σ ∧ (v j).val = val P G σ :=
    (restrict_mem_iff P tr hc ho G _).mp (v j).prop
  let a : J → ↥Y := fun j => ⟨(names j).choose, (names j).choose_spec.1⟩
  have read (j : J) : (v j).val = val P G (a j).val := (names j).choose_spec.2.2
  have evaluate (z : extension P G) {τ : ZFSet.{u}} (ht : τ ∈ W.X) (hz : z.val = val P G τ) :
      @Formula.Realize language _ (structureOn (val P G R) (extension P G)) _ φ
        (Sum.elim (inclusion subG ∘ v) (fun _ => z)) ↔
      ∃ p ∈ G, force W.X P.carrier P.orderCode R
        (Sum.elim (fun j => (a j).val) (fun _ => τ)) φ Fin.elim0 p.val := by
    refine truth P S hg (sub hR) φ _ ?_ _ ?_
    · rintro (j | j)
      · exact sub (a j).prop
      · exact ht
    · rintro (j | j)
      · exact read j
      · exact hz
  obtain ⟨τ, ht, hn, hz⟩ := (mem_extension P G _).mp x.prop
  obtain ⟨p, hp, hf⟩ := (evaluate x ht hz).mp hx
  obtain ⟨σ, hs, hn', hf'⟩ := reflect_forced_witness P S tr hc ho hR e φ a p ht hn hf
  let y : extension (restrict P tr hc ho) G :=
    ⟨_, (restrict_mem_iff P tr hc ho G _).mpr ⟨σ, hs, hn', rfl⟩⟩
  exact ⟨y, (evaluate (inclusion subG y) (sub hs) rfl).mpr ⟨p, hp, hf'⟩⟩

/-- The original generic restricts to the smaller ground. A named predicate
evaluates to an actual member of its extension and is unchanged upstairs. -/
theorem lift_named (P : InternalForcing W.X) (S : Schemes W)
    {G : Set P.Conditions} (hg : Generic P G)
    (tr : Y.IsTransitive) (hc : P.carrier ∈ Y) (ho : P.orderCode ∈ Y) (hR : R ∈ Y)
    (hr : HereditaryName P R) (e : Elementary B Y W.A W.X) :
    Generic (restrict P tr hc ho) G ∧
    val P G R ∈ extension (restrict P tr hc ho) G ∧
    Elementary (val P G R) (extension (restrict P tr hc ho) G)
      (val P G R) (extension P G) :=
  ⟨restrict_generic P tr hc ho e.choose hg,
    (restrict_mem_iff P tr hc ho G _).mpr ⟨R, hR, hr, rfl⟩,
    lift_elementary P S hg tr hc ho hR e⟩

end IU.CardinalFoundation.Survival
