import FaceSupport1794

/-! The two branches of §17.9.4 for the whole Boolean name domain.
This asserts no identification with an independently given ZFC model. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Full
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

open scoped Ordinal

theorem continuum_iff (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      G.holds (continuum B κ) ↔ SetBijection m.U m.K m.R := by
  have h := continuumT (B := B) κ
  unfold Truth at h
  filter_upwards [h,internal_size (Cantor B) κ] with M hc hs G m
  exact (hc G).trans ((hs G).symm.trans m.continuum_iff.symm)

theorem sameValue [Nontrivial I] [Fintype I] (X : I → Type u) (κ : Cardinal.{u}) (τ : Ordinal.{u}) :
    arrays X κ (lengthName B τ) = families X κ (lengthName B τ) := by
  let J := lengthName B τ
  have a := arraysT X κ J
  have f := familiesT X κ J
  unfold Truth at a f
  have h : ∀ᶠ M in club, ∀ G : Generic M B, G.holds (arrays X κ J) ↔ G.holds (families X κ J) := by
    filter_upwards [a,f,model (B := B) κ κ,interpretation (B := B) κ κ,
      domains (B := B) κ X,length (B := B) τ] with M ha hf hm hi hd hl G
    let m := hi G (hm G)
    let r := ref m (hl G).own
    exact ((ha G).trans (arraysR m (hd G) r)).trans
      (((hd G).familyIn_iff (hl G) m.model.founded m.kur (PSet.Equiv.refl _) m.im).symm.trans
        ((hf G).trans (familiesR m (hd G) r)).symm)
  exact le_antisymm (reflect (h.mono fun _ e G => (e G).mp))
    (reflect (h.mono fun _ e G => (e G).mpr))

theorem sameBelow [Nontrivial I] [Fintype I] (X : I → Type u) (κ q : Cardinal.{u}) (J : Name B) :
    mem J (ord B q) ⊓ arrays X κ J = mem J (ord B q) ⊓ families X κ J := by
  have a := arraysT X κ J
  have f := familiesT X κ J
  unfold Truth at a f
  have h : ∀ᶠ M in club, ∀ G : Generic M B, In G J (ord B q) →
      (G.holds (arrays X κ J) ↔ G.holds (families X κ J)) := by
    filter_upwards [a,f,own J,model (B := B) κ κ,interpretation (B := B) κ κ,
      domains (B := B) κ X,roster (B := B) q,diagonalS fun i : Color q =>
        length (B := B) i.toOrd.val] with M ha hf hj hm hi hd hr hl G he
    let m := hi G (hm G)
    obtain ⟨i,eq⟩ := ((hr G).2 J hj).mp he
    let o := hl _ i.property G
    have e := (collapse_eq m.model.founded m.model.ext (value G _ hj) (value G _ o.own)).mpr
      (value_eq.mpr eq)
    exact ((ha G).trans (arraysR m (hd G) (ref m hj))).trans
      (((hd G).familyIn_iff o m.model.founded m.kur e m.im).symm.trans
        ((hf G).trans (familiesR m (hd G) (ref m hj))).symm)
  apply le_antisymm <;> apply reflect <;> filter_upwards [h] with M hm G
  · rw [G.inf,G.inf]
    exact fun e => ⟨e.1,(hm G e.1).mp e.2⟩
  · rw [G.inf,G.inf]
    exact fun e => ⟨e.1,(hm G e.1).mpr e.2⟩

structure OnAxes (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u})
    {I : Type u} [Nontrivial I] (X : I → Type u) : Prop where
  ground : Ground X κ θ
  sizes : FaceSizes B κ θ X
  exact : continuum B κ ≤ minimum X κ (ord B (2 ^ κ))
  represent : ∀ (τ : Ordinal.{u}) (W : Name B),
    ∃ L, mem W (space (lengthName B τ) (decoders B I κ)) ≤
      mem L (banks B I κ τ) ⊓ linkRows I κ τ W L
  equal : ∀ τ, arrays X κ (lengthName B τ) = families X κ (lengthName B τ)
  mixed : ∀ J : Name B, mem J (ord B (2 ^ κ)) ⊓ arrays X κ J =
    mem J (ord B (2 ^ κ)) ⊓ families X κ J
  upper : ∃ W, continuum B κ ≤ mem W (space (ord B (2 ^ κ)) (decoders B I κ)) ⊓
    allNameAll (tables B X) (row X κ (ord B (2 ^ κ)) W)
  lower : ∀ J W : Name B, ∃ A,
    (continuum B κ ⊓ mem J (ord B (2 ^ κ))) ⊓ mem W (space J (decoders B I κ)) ≤
      mem A (tables B X) ⊓ (row X κ J W A)ᶜ

def AllNames (B : Type u) [CompleteBooleanAlgebra B] (κ θ : Cardinal.{u}) :=
  θ < κ ∧ Power.Exact B κ (2 ^ κ) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u),
      Fintype.card I = n ∧ OnAxes B κ θ X

theorem transfer (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (ht : IU1631.Result B κ) : AllNames B κ (theta κ.ord.cof) := by
  have hb := hc.le.trans (mu_le_theta _)
  have hl := theta_lt hk hs hc
  refine ⟨hl,Power.exact hk.aleph0_le ht,fun n hn => ?_⟩
  obtain ⟨I,hi,hnt,X,hn',hx⟩ := ground_faces hk hs hc n hn
  have e := support hk.aleph0_le ht hb hl hx
  obtain ⟨W,hw⟩ := attain X κ (ord B (2 ^ κ))
  exact ⟨I,hi,hnt,X,hn',hx,faceSizes ht hb hl (fun i => (hx.axes i).le),e,
    fun τ => realizeName κ τ X,sameValue X κ,sameBelow X κ _,
    ⟨W,((e.trans inf_le_left).trans inf_le_left).trans_eq hw⟩,omitted X κ e⟩

def CohenNames (κ θ : Cardinal.{u}) :=
  CohenExtension κ θ ∧ Power.Exact (CohenAlgebra κ) ℵ₀ κ ∧
    continuum (CohenAlgebra κ) κ = ⊤ ∧ AllNames (CohenAlgebra κ) κ θ

theorem cohenNames (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (h : CohenExtension κ (theta κ.ord.cof)) : CohenNames κ (theta κ.ord.cof) :=
  ⟨h,cohen_real_count hs hc,continuumTop (cohen_real_count hs hc),
    transfer hk hs hc (cohen_transfer hs hc)⟩

theorem face_domain_17_9_4 :
    ((∀ a : Cardinal.{u}, ℵ₀ ≤ a → 2 ^ a = Order.succ a) →
      CohenNames (ℵ_ ω₁ : Cardinal.{u}) (ℵ_ ω)) ∧
    (∀ κ : Cardinal.{u}, κ.IsSingular → κ.IsStrongLimit → ℵ₀ < κ.ord.cof →
      (∀ (B : Type u) [CompleteBooleanAlgebra B], #(Index B (Color κ)) = κ →
        BooleanExtension B κ (theta κ.ord.cof) ∧ AllNames B κ (theta κ.ord.cof)) ∧
      CohenNames κ (theta κ.ord.cof)) := by
  obtain ⟨jump,all⟩ := internal_missing_face_tables_17_9_4.{u}
  constructor
  · intro hg
    obtain ⟨hk,hs,hc,eq⟩ := gch_axes hg
    rw [← eq]
    exact cohenNames hk hs hc (eq.symm ▸ jump hg)
  · intro k hk hs hc
    obtain ⟨b,c⟩ := all k hk hs hc
    exact ⟨fun B _ hp => ⟨b B hp,transfer hk hs hc (result_of_count hk.aleph0_le hp)⟩,
      cohenNames hk hs hc c⟩

end IU1794.Extension.Internal.Full
end
