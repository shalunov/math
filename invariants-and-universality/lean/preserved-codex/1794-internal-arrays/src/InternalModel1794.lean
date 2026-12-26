import OrdinalValues1794

/-! Cardinal, powerset and function assertions in one ordinary transitive
interpretation, on the very same witnesses as the generic theorem. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1794.Extension.Internal
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}}
  {κ θ : Cardinal.{u}} {G : Generic M B}

structure Interpretation (G : Generic M B) (κ θ : Cardinal.{u}) : Prop where
  model : Model G κ θ
  laws : Laws G
  kur : Kuratowski G laws.pairs
  join : Joins G laws.pairs
  im : Images G laws.pairs
  count : Own M (ord B ℵ₀)
  k : Own M (ord B κ)
  t : Own M (ord B θ)
  q : Own M (ord B (2 ^ κ))
  real : Own M (Cantor B)
  power : Own M (Power.name B κ)

theorem interpretation (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ G : Generic M B, Model G κ θ → Interpretation G κ θ := by
  filter_upwards [laws (B := B),kuratowski (B := B),images (B := B),joins (B := B),own (ord B ℵ₀),
    own (ord B κ),own (ord B θ),own (ord B (2 ^ κ)),own (Cantor B),own (Power.name B κ)]
    with M hl hk hi hj hn hκ ht hq hr hp G m
  exact ⟨m,hl G,hk G _,hj G _,hi G _,hn,hκ,ht,hq,hr,hp⟩

namespace Interpretation
variable (m : Interpretation G κ θ)
abbrev U := universeSet m.model.founded
abbrev omega := collapse m.model.founded (value G _ m.count)
abbrev K := collapse m.model.founded (value G _ m.k)
abbrev T := collapse m.model.founded (value G _ m.t)
abbrev Q := collapse m.model.founded (value G _ m.q)
abbrev R := collapse m.model.founded (value G _ m.real)
abbrev P := collapse m.model.founded (value G _ m.power)

theorem continuum_iff : SetBijection m.U m.K m.R ↔ InternalSize G (Cantor B) κ :=
  Iff.trans ⟨of_set_bijection m.model.founded m.model.ext m.kur m.laws _ _,
    set_bijection m.model.founded m.model.ext m.kur _ _⟩
    (equinumerous_iff m.laws m.model.labels m.k m.real)

theorem full_sets (a b : World G) :
    (∃ p ∈ m.U, FullSubsets m.U (collapse m.model.founded a) p) ∧
    ∃ f ∈ m.U, FullFunctions m.U (collapse m.model.founded a) (collapse m.model.founded b) f := by
  obtain ⟨_,_,f,_,_,h,_⟩ := m.laws.full a b
  refine ⟨?_,⟨_,inUniverse m.model.founded f,collapse_space m.model.founded m.model.ext m.kur h⟩⟩
  induction a using Quotient.inductionOn with
  | _ v =>
    have hp := m.laws.powerOf v.property
    exact ⟨_,inUniverse m.model.founded _,collapse_power m.model.founded m.model.ext hp⟩

structure Realization : Prop where
  transitive : ∀ x ∈ m.U, ∀ y ∈ x, y ∈ m.U
  ordOmega : PresentedOrdinal m.omega (Trace M N)
  ordK : PresentedOrdinal m.K (Trace M (Color κ))
  ordT : PresentedOrdinal m.T (Trace M (Color θ))
  ordQ : PresentedOrdinal m.Q (Trace M (Color (2 ^ κ)))
  orderType : Ordinal.type (α := Trace M N) (· < ·) = (ℵ₀ : Cardinal.{u}).ord
  naturalNumbers : Nonempty (Trace M N ≃ ℕ)
  reals : FullSubsets m.U m.omega m.R
  subsets : FullSubsets m.U m.K m.P
  continuum : SetBijection m.U m.K m.R
  power : SetBijection m.U m.Q m.P
  kappa : SetInitial m.U m.K
  minimum : SetInitial m.U m.Q
  strict : m.T ⊆ m.K ∧ ¬SetAtMost m.U m.K m.T
  arities : ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
    (X : I → Type u) (d : Domains G κ X), Fintype.card I = n ∧
      Ground X κ θ ∧ InterpretedFaces G κ θ X ∧ d.Exact m.model.founded m.model.omega m.Q m.T

theorem assemble (h : Conclusion G κ θ) (hc : InternalSize G (Cantor B) κ)
    (ha : ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
      (X : I → Type u) (d : Domains G κ X), Fintype.card I = n ∧
        Ground X κ θ ∧ InterpretedFaces G κ θ X ∧ d.Exact m.model.founded m.model.omega m.Q m.T) :
    m.Realization := by
  have w := m.model.founded
  have e := m.model.ext
  have k := m.kur
  obtain ⟨_,_,hr⟩ := m.model.reals
  obtain ⟨_,_,hp⟩ := m.model.subsets
  refine ⟨fun _ hx _ hy => transitive w hx hy,
    present w e m.model.omega m.count,present w e m.model.labels m.k,
    present w e m.model.bound m.t,present w e m.model.indices m.q,
    (omega_type m.model.naturals).trans (ord_eq_omega0.mpr rfl).symm,
    m.model.naturals,collapse_power w e hr,
    collapse_power w e hp,m.continuum_iff.mpr hc,
    set_bijection w e k _ _ ((equinumerous_iff m.laws m.model.indices m.q m.power).mpr h.powerGraph),
    set_initial w e k _ (initialIn _ m.k h.kappa),
    set_initial w e k _ (initialIn _ m.q h.power.initial),⟨?_,?_⟩,ha⟩
  · apply PSet.subset_iff.mpr
    intro z hz
    obtain ⟨u,hu,eu⟩ := (collapse_mem w _ _).mp hz
    apply (PSet.Mem.congr_left eu).mpr
    apply (collapse_belongs w e _ _).mpr
    induction u using Quotient.inductionOn with
    | _ v => exact h.strict.1 _ v.property hu
  · exact fun h' => h.strict.2 ((atMost_iff _ m.k m.t).mp ((setAtMost_iff w e k _ _).mp h'))

end Interpretation

theorem realize_all (hk : κ.IsSingular) (hs : κ.IsStrongLimit) (hc : ℵ₀ < κ.ord.cof)
    (ht : IU1631.Result B κ) :
    ∀ᶠ M in club, ∀ G : Generic M B, ∀ m : Interpretation G κ (theta κ.ord.cof),
      InternalSize G (Cantor B) κ → Conclusion G κ (theta κ.ord.cof) → m.Realization := by
  let t := theta κ.ord.cof
  let q := (2 ^ κ : Cardinal.{u})
  have hθ := theta_lt hk hs hc
  have hb : ℵ₀ ≤ t := hc.le.trans (mu_le_theta _)
  have h : ∀ᶠ M in club, ∀ n : ULift.{u} ℕ, 2 ≤ n.down →
      ∀ G : Generic M B, ∀ m : Interpretation G κ t, Size G (Cantor B) κ →
      ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I) (X : I → Type u) (d : Domains G κ X),
        Fintype.card I = n.down ∧ Ground X κ t ∧ InterpretedFaces G κ t X ∧
        d.Exact m.model.founded m.model.omega m.Q m.T := by
    apply each
    intro n
    by_cases h' : 2 ≤ n.down
    · obtain ⟨I,hi,hnt,X,hn,hx⟩ := ground_faces hk hs hc n.down h'
      have hl := diagonalS fun j : Color q => (indexing (B := B) I κ j.toOrd.val).and
        (length (B := B) j.toOrd.val)
      filter_upwards [domains (B := B) κ X,interpreted hk.aleph0_le ht hb hθ hx,
        indexing (B := B) I κ q.ord,length (B := B) q.ord,hl,face_closed X]
        with M d f s o l c _ G m hr
      have hf := f G hr
      exact ⟨I,hi,hnt,X,d G,hn,hx,hf,(d G).exact m.model.founded m.model.omega m.kur m.join m.im
        m.t m.q m.model.indices c hf.number (s G) (o G)
        (fun j hj => ⟨(l j hj).1 G,(l j hj).2 G⟩)⟩
    · exact Eventually.of_forall fun _ hn => (h' hn).elim
  filter_upwards [h,internal_size (Cantor B) κ] with M ha hi G m hr hcon
  exact m.assemble hcon hr (fun n hn => ha ⟨n⟩ hn G m ((hi G).mp hr))

end IU1794.Extension.Internal
end
