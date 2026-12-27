import IUActualSurvivalBase
import IUActualSurvivalTruth

/-! Separation on the actual extension. A strengthened entry condition and
the forcing computation for the selected formula share one condition. -/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative IUActualGroundForcing
universe u

variable {I : Type} {W : Arena.{u}} (P : InternalForcing W.X) (S : Schemes W)
  {G : Set P.Conditions} (hg : Generic P G) {R : ZFSet.{u}} (hR : R ∈ W.X)

/-- Ground parameters are the representatives of the free variables,
the two forcing codes, the predicate name, and the domain name. -/
def selected (φ : language.Formula (I ⊕ Fin 1))
    (U : Arena.{u}) (w : Val (I ⊕ Fin 4) U) (x p : ZFSet.{u}) : Prop :=
  supports (w (.inr 0)).val (w (.inr 1)).val (w (.inr 3)).val x p ∧
    force U.X (w (.inr 0)).val (w (.inr 1)).val (w (.inr 2)).val
      (Sum.elim (fun i => (w (.inl i)).val) (fun _ => x)) φ Fin.elim0 p

theorem DP.selected (φ : language.Formula (I ⊕ Fin 1)) :
    DP.{u} (I := (I ⊕ Fin 4) ⊕ Fin 2) (fun U w =>
      Survival.selected φ U (w ∘ Sum.inl) (w (.inr 0)).val (w (.inr 1)).val) := by
  have a (i) := DF.var.{u} (I := (I ⊕ Fin 4) ⊕ Fin 2) (.inl (.inr i))
  have x := DF.var.{u} (I := (I ⊕ Fin 4) ⊕ Fin 2) (.inr 0)
  have p := DF.var.{u} (I := (I ⊕ Fin 4) ⊕ Fin 2) (.inr 1)
  refine (DP.supports (a 0) (a 1) (a 3) x p).and ?_
  refine DP.force (v := fun _ v =>
    Sum.elim (fun i => (v (.inl (.inl i))).val) (fun _ => (v (.inr 0)).val))
    (b := fun _ _ => Fin.elim0) φ (a 0) (a 1) (a 2) ?_ (fun i => i.elim0) p
  rintro (i | i)
  · exact DF.var (I := (I ⊕ Fin 4) ⊕ Fin 2) (.inl (.inl i))
  · exact x

include hR in
theorem extensionSeparate [Finite I]
    (F : ∀ U : Arena.{u}, Val I U → ZFSet.{u} → Prop)
    (dp : DP (I := I ⊕ Fin 1) (fun U w => F U (w ∘ Sum.inl) (w (.inr 0)).val))
    (v : Val I (extensionArena P S hg R)) {d : ZFSet.{u}}
    (hd : d ∈ (extensionArena P S hg R).X) :
    DecisionFormula.Separate (extensionArena P S hg R).X d
      (F (extensionArena P S hg R) v) := by
  let := Fintype.ofFinite I
  let U := extensionArena P S hg R
  obtain ⟨φ,spec⟩ := dp
  obtain ⟨τ,hτ,hn,rfl⟩ := (mem_extension P G _).mp hd
  have names (j : I) : ∃ σ ∈ W.X, HereditaryName P σ ∧ (v j).val = val P G σ :=
    (mem_extension P G _).mp (v j).prop
  let a : Val I W := fun j => ⟨(names j).choose,(names j).choose_spec.1⟩
  let w : Val (I ⊕ Fin 4) W := Sum.elim a
    ![⟨_,P.carrier_mem⟩,⟨_,P.order_mem⟩,⟨_,hR⟩,⟨_,hτ⟩]
  let args (x : ZFSet.{u}) : I ⊕ Fin 1 → ZFSet.{u} :=
    Sum.elim (fun i => (a i).val) (fun _ => x)
  have bounds (x : ZFSet.{u}) (hx : x ∈ W.X) (j) : args x j ∈ W.X := by
    cases j with
    | inl i => exact (a i).prop
    | inr i => exact hx
  have read (z : ZFSet.{u}) (hz : z ∈ extension P G)
      (x : ZFSet.{u}) (hx : x ∈ W.X) (he : z = val P G x) :
      F U v z ↔ ∃ p ∈ G, force W.X P.carrier P.orderCode R (args x) φ Fin.elim0 p.val := by
    let t : Val (I ⊕ Fin 1) U := Sum.elim v (fun _ => ⟨z,hz⟩)
    refine (spec U t).symm.trans (truth P S hg hR φ _ (bounds x hx) t ?_)
    rintro (j | j)
    · exact (names j).choose_spec.2.2
    · exact he
  refine ⟨ZFSet.sep (F U v) (val P G τ),?_,fun _ _ => ZFSet.mem_sep⟩
  refine namedSubset P S G (W.base.sUnion (W.base.sUnion hτ)) (selected φ)
    (DP.selected φ) w (fun _ _ p h => support_name P (p := p) h.1 hn) _ ?_
  intro z
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨h,hf⟩
    have hz := extension_transitive P G hd h
    obtain ⟨x,q,he,hq,rfl⟩ := (mem_val P G _ _).mp h
    have hx := P.child_mem hτ he
    obtain ⟨r,hr,t⟩ := (read _ hz x hx rfl).mp hf
    obtain ⟨p,hp,h₁,h₂⟩ := hg.directed hq hr
    exact ⟨x,child_bound he,p,hp,⟨entry_support P he h₁,
      force_mono P S hR φ _ (bounds x hx) Fin.elim0 (fun i => i.elim0) h₂ t⟩,rfl⟩
  · rintro ⟨x,hx,p,hp,⟨hs,hf⟩,rfl⟩
    have h : val P G x ∈ val P G τ := support_val P hg hp hs
    have ht := W.tr.mem_trans hx (W.base.sUnion (W.base.sUnion hτ))
    exact ⟨h,(read _ (extension_transitive P G hd h) x ht rfl).mpr ⟨p,hp,hf⟩⟩

end IU.CardinalFoundation.Survival
