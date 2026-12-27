import Powers1795

/-! Partial covering graphs, the full power ordinal, and current size
of the ground bound. No preservation of the latter is presumed. -/
noncomputable section
namespace IU1795.Full
open Cardinal EastonBV EastonBV.Name EastonBV.SetFormula IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Full
universe u
variable {Ω X Y Z I : Type u} {κ θ q : Cardinal.{u}} {w : Ω}
variable {A J : Obj Ω}

theorem ontoAt (r : Code w A X) (s : Code w J Y) :
    w ∈ Power.onto A J ↔ #X ≤ #Y := by
  simp only [Power.onto,bankFunctionTruth,bankCoverageTruth,supAt,infAt,meetAt,Set.mem_himp_iff]
  constructor
  · rintro ⟨F,hf,hc⟩
    have chooseKey (x : X) : ∃ y, Edge w F (s.put y) (r.put x) := by
      obtain ⟨i,hi,p⟩ := hc _ (r.typed x)
      obtain ⟨y,hy⟩ := s.cover _ hi
      exact ⟨y,Edge.move p hy (.refl _) (.refl _)⟩
    choose k hk using chooseKey
    apply mk_le_of_injective (f := k)
    intro x z e
    have he := hk x
    rw [e] at he
    exact r.inj (hf _ (s.typed _) _ (r.typed x) _ (r.typed z) ⟨he,hk z⟩)
  · intro h
    obtain ⟨k⟩ := (Cardinal.le_def _ _).mp h
    let F : Obj Ω := .sup X (fun x => pair (s.put (k x)) (r.put x)) (fun _ => ⊤)
    have test (a b : Obj Ω) :
        Edge w F a b ↔ ∃ x, EqAt w a (s.put (k x)) ∧ EqAt w b (r.put x) := by
      change w ∈ (⨆ x, (⊤ : Set Ω) ⊓ beq (pair a b) (pair (s.put (k x)) (r.put x))) ↔ _
      simp only [supAt,top_inf_eq,canonicalPair_beq_eq,meetAt,EqAt]
    refine ⟨F,fun i _ a _ b _ v => ?_,fun a ha => ?_⟩
    · obtain ⟨x,hx,ax⟩ := (test _ _).mp v.1
      obtain ⟨y,hy,by'⟩ := (test _ _).mp v.2
      obtain rfl := k.injective (s.inj (hx.symm.trans hy))
      exact ax.trans by'.symm
    · obtain ⟨x,hx⟩ := r.cover _ ha
      exact ⟨_,s.typed (k x),(test _ _).mpr ⟨x,.refl _,hx⟩⟩

theorem axisAt (w : Ω) (θ : Cardinal.{u}) (X : Type u) :
    w ∈ Power.onto (checkedCarrier (Set Ω) X) (ord (Set Ω) θ) ↔ #X ≤ θ := by
  rw [ontoAt (codes w X) (colors w θ),mk_ord_toType]

theorem strictAt (w : Ω) (κ θ : Cardinal.{u}) :
    w ∈ (Power.onto (ord (Set Ω) κ) (ord (Set Ω) θ))ᶜ ↔ θ < κ := by
  rw [Set.mem_compl_iff,ontoAt (colors w κ) (colors w θ),mk_ord_toType,mk_ord_toType,not_le]

theorem shortAt {q : Cardinal.{u}} (j : Obj Ω) (hj : Holds w j (ord (Set Ω) q)) :
    ∃ (o : Ordinal.{u}), #o.ToType < q ∧ Nonempty (Code w j o.ToType) := by
  obtain ⟨i,hi⟩ := (colors w q).cover _ hj
  exact ⟨i.toOrd.val,(mk_toType _).trans_lt (lt_ord.mp i.toOrd.property),
    ⟨(ordinals w _).atSet hi⟩⟩

theorem lengthAt (w : Ω) (h : #Y < q) :
    Holds w (lengthName (Set Ω) (#Y).ord) (ord (Set Ω) q) := by
  unfold Holds lengthName
  rw [show ord (Set Ω) q = check (ordPreset q.ord) from rfl,check_mem_exact,
    ite_eq_left (ordPreset_mem_of_lt (ord_lt_ord.mpr h))]
  trivial

theorem countedAt (h : Power.Exact (Set Ω) κ q) (w : Ω) : q = 2 ^ κ := by
  obtain ⟨e⟩ := h.enumeration
  exact (powerAt w κ q).mp ((supAt _ _).mpr ⟨e.val,by rw [bij_top e]; trivial⟩)

end IU1795.Full
