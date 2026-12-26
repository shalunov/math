import FaceWitness1794

/-! The continuum is tested locally. The lower bound quantifies over an
arbitrary name J below the power ordinal, including mixed names. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal.Full
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

def continuum (B : Type u) [CompleteBooleanAlgebra B] (κ : Cardinal.{u}) : B :=
  ⨆ f : Color κ → Name B, bij (Cantor B) f

theorem continuumT (κ : Cardinal.{u}) :
    Truth (continuum B κ) (fun _ G => Size G (Cantor B) κ) :=
  Truth.some fun _ => truth_bij _ _

theorem continuumTop (h : Power.Exact B ℵ₀ κ) : continuum B κ = ⊤ := by
  obtain ⟨e⟩ := h.enumeration
  exact top_unique ((bij_top e).ge.trans (le_iSup _ e.val))

variable [Nontrivial I] {X : I → Type u}
def minimum (X : I → Type u) (κ : Cardinal.{u}) (Q : Name B) : B :=
  (arrays X κ Q ⊓ families X κ Q) ⊓
  allNameAll Q fun J => (arrays X κ J)ᶜ ⊓ (families X κ J)ᶜ

theorem support [Fintype I] (hk : ℵ₀ ≤ κ) (ht : IU1631.Result B κ)
    (hb : ℵ₀ ≤ θ) (hlt : θ < κ) (hx : Ground X κ θ) :
    continuum B κ ≤ minimum X κ (ord B (2 ^ κ)) := by
  let q := (2 ^ κ : Cardinal.{u})
  let Q := ord B q
  have lo := allT Q fun J => (arraysT X κ J).neg.and (familiesT X κ J).neg
  have up := (arraysT X κ Q).and (familiesT X κ Q)
  have c := continuumT (B := B) κ
  unfold Truth at lo up c
  apply reflect
  filter_upwards [lo,up,c,model (B := B) κ θ,interpretation (B := B) κ θ,
    face_number hk ht hb hlt hx,any_axes (B := B) κ θ X] with M hl hu hc hm hi hn ha G h
  let m := hi G (hm G)
  obtain ⟨d,e⟩ := ha G m (hn G ((hc G).mp h))
  obtain ⟨_,_,_,_,au,fu⟩ := e.upper
  refine G.inf.mpr ⟨(hu G).mpr ⟨(arraysR m d (ref m m.q)).mpr au,
    (familiesR m d (ref m m.q)).mpr fu⟩,(hl G).mpr ?_⟩
  intro J hJ hj
  obtain ⟨_,_,_,_,_,al,fl,_⟩ := e.lower _ ((member m (ref m hJ) (ref m m.q)).mp hj)
  exact ⟨fun a => al ((arraysR m d (ref m hJ)).mp a),
    fun f => fl ((familiesR m d (ref m hJ)).mp f)⟩

variable (X κ) (J W A : Name B)
def rowN (G : Generic M B) :=
  someN G J fun i => someN G (decoders B I κ) fun D =>
    In G (pair i D) W ∧ someN G (labels B X κ) (runN X κ G D A)

theorem rowT : Truth (row X κ J W A) (fun _ G => rowN κ X J W A G) :=
  exT _ fun _ => exT _ fun _ => (Truth.atom _).and (exT _ fun _ => runT _ _ _ _ _)

variable {X κ J W A}
theorem moveRow {V C : Name B} (hw : Same G W V) (ha : Same G A C)
    (h : rowN κ X J W A G) : rowN κ X J V C G := by
  obtain ⟨i,hi,hj,D,hd,hr,p,F,hf,hl,v⟩ := h
  refine ⟨i,hi,hj,D,hd,hr,In.move p (same_refl _) hw,F,hf,hl,fun x hx => ?_⟩
  obtain ⟨t,ht,hm,y,hy,he,r,s⟩ := v x hx
  exact ⟨t,ht,hm,y,hy,he,In.move r (same_refl _) ha,s⟩

theorem attain (X : I → Type u) (κ : Cardinal.{u}) (J : Name B) :
    ∃ W, arrays X κ J = mem W (space J (decoders B I κ)) ⊓
      allNameAll (tables B X) (row X κ J W) := by
  unfold arrays allNameSome
  apply Exists.imp (fun _ e => Eq.symm e)
  apply Raw.maximum
  intro W V
  have h (L : Name B) := allT (tables B X) (rowT κ X J L)
  apply reflect
  filter_upwards [show ∀ᶠ M in club, ∀ G : Generic M B, _ ↔ _ from h W,
    show ∀ᶠ M in club, ∀ G : Generic M B, _ ↔ _ from h V] with M u v G e
  rw [G.inf,G.inf,u] at e
  rw [G.inf,v]
  exact ⟨In.move e.2.1 e.1 (same_refl _),fun A ha hm =>
    moveRow e.1 (same_refl _) (e.2.2 A ha hm)⟩

theorem omitted (X : I → Type u) (κ : Cardinal.{u}) {p : B} {Q : Name B}
    (hp : p ≤ minimum X κ Q) (J W : Name B) :
    ∃ A, (p ⊓ mem J Q) ⊓ mem W (space J (decoders B I κ)) ≤
      mem A (tables B X) ⊓ (row X κ J W A)ᶜ := by
  let r (A : Name B) := mem A (tables B X) ⊓ (row X κ J W A)ᶜ
  have s : ∃ A, r A = ⨆ a, r a := by
    apply Raw.maximum
    intro a b
    have u := (rowT κ X J W a).neg
    have v := (rowT κ X J W b).neg
    unfold Truth at u v
    apply reflect
    filter_upwards [u,v] with M hu hv G e
    unfold r at *
    rw [G.inf,G.inf,hu] at e
    rw [G.inf,hv]
    exact ⟨In.move e.2.1 e.1 (same_refl _),
      fun h => e.2.2 (moveRow (same_refl _) (Same.symm e.1) h)⟩
  obtain ⟨A,hA⟩ := s
  refine ⟨A,hA.ge.trans' ?_⟩
  have h : p ⊓ mem J Q ≤ (arrays X κ J)ᶜ :=
    (le_himp_iff.mp ((hp.trans inf_le_right).trans (iInf_le _ J))).trans inf_le_left
  have u := le_iSup (fun V => mem V (space J (decoders B I κ)) ⊓
    allNameAll (tables B X) (row X κ J V)) W
  have v : (p ⊓ mem J Q) ⊓ mem W (space J (decoders B I κ)) ≤
      (allNameAll (tables B X) (row X κ J W))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    rw [disjoint_iff_inf_le,inf_assoc]
    exact (inf_le_inf h u).trans compl_inf_eq_bot.le
  unfold allNameAll at v
  simp only [compl_iInf,himp_eq,compl_sup,compl_compl] at v
  exact v.trans (iSup_mono fun _ => (inf_comm _ _).le)

end IU1794.Extension.Internal.Full
end
