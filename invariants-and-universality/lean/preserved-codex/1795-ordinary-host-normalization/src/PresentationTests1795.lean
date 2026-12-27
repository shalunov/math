import NormalizedHosts1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Normalize
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Rl J L W Y : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}

variable {H : Hosts V} {C : ResultCode M V κ Rl}
  {I : Type u} [Nontrivial I] {f table : S.{u}}

/-- The actual test graph refines every open neighborhood in each
given topology. The smaller open is one of the original indexed opens. -/
def cofinalTests (C : ResultCode M V κ Rl) (H : Hosts V) (J L Y f : S.{u}) :=
  ∀ h ∈ J, ∀ d : Row, Entry V (segment M κ) L Y h d →
    ∀ U ∈ d.opens, d.e ∈ U → ∃ i ∈ segment M κ, d.atIndex i d.e ∧
    ∃ a ∈ segment M κ, H.suitable C h d.e i a ∧ ∃ j ∈ d.idx, d.atIndex j d.e ∧
    ∀ x ∈ d.X, (d.atIndex j x → pairSet (pairSet h a) x ∈ f) ∧
      (pairSet (pairSet h a) x ∈ f → x ∈ U)

theorem Normalized.cofinal (p : Normalized C J L Y H) (u : H.available C J f) :
    cofinalTests C H J L Y f := by
  intro h hh d hd U o e
  obtain ⟨r,b,_⟩ := p.hosts h hh d hd
  have g := hd.laws
  obtain ⟨i,hi,_,v,w,t,s⟩ := g.globalBase _ o _ e
  have x : d.atIndex i d.e := ⟨_,v,w,t⟩
  obtain ⟨a,ha,z,j,_,q,k⟩ :=
    u h hh _ b i (g.bounded _ hi) ((r.basic _ _).mpr x)
  have y := (r.basic _ _).mp q
  obtain ⟨_,_,l,_⟩ := y
  refine ⟨i,g.bounded _ hi,x,a,ha,z,j,(typed g.indexed l).1,(r.basic _ _).mp q,fun x hx => ?_⟩
  obtain ⟨v₁,v₂⟩ := k x (r.pool _ hx) ((r.pt _).mpr hx)
  exact ⟨fun a => v₁ ((r.basic _ _).mpr a),
    fun a => s _ ((g.inOpen w).mp ((r.basic _ _).mp (v₂ a)))⟩

def excludes (C : ResultCode M V κ Rl) (H : Hosts V) (J L Y f table : S.{u})
    (X : I → Type u) {n : ℕ} (p : Fin n ≃ I) :=
  ∀ h ∈ J, ∀ d : Row, Entry V (segment M κ) L Y h d →
    ∀ outer ∈ segment M κ, ∀ a ∈ segment M κ, H.suitable C h d.e outer a →
      ∀ F, H.pointData (segment M ℵ₀) h (axisSet M (TaggedFace X)) F →
        H.disagreement h a f F table X M p Rl

theorem Normalized.exclude (r : Normalized C J L Y H) {n : ℕ} {X : I → Type u}
    {p : Fin n ≃ I} (u : H.obstructs C J f table X p) :
    excludes C H J L Y f table X p := by
  intro h hh d hd
  obtain ⟨_,b,o⟩ := r.hosts h hh d hd
  exact u h hh _ b o

/-- A single test graph works for the whole roster. The table is chosen
before any row, test or stream of point data. -/
def rosterObstruction (C : ResultCode M V κ Rl) (H : Hosts V) (θ : Cardinal.{u})
    (J L Y : S.{u}) :=
  ∃ f, H.testGraph C J f ∧ cofinalTests C H J L Y f ∧
    ∀ n : ℕ, 2 ≤ n → ∃ (I : Type u) (_ : Fintype I) (_ : Nontrivial I)
      (X : I → Type u) (v : View M X κ), Fintype.card I = n ∧ Ground X κ θ ∧
      (∀ i, axisSet M (X i) ∈ base M) ∧ v.reals = Rl ∧ DomainsIn V θ v ∧
      ∀ p : Fin n ≃ I, ∃ W table, H.Miss C (orderKeys M p) v J W table ∧
        excludes C H J L Y f table X p

theorem Normalized.obstruction (r : Normalized C J L Y H) (u : H.againstList C θ J) :
    rosterObstruction C H θ J L Y := by
  obtain ⟨f,hf,v,q⟩ := u
  refine ⟨f,hf,r.cofinal v,fun n hn => ?_⟩
  obtain ⟨I,hi,nt,X,v,e,g,a,b,t,z⟩ := q n hn
  refine ⟨I,hi,nt,X,v,e,g,a,b,t,fun p => ?_⟩
  obtain ⟨w,l,miss,k⟩ := z p
  exact ⟨w,l,miss,r.exclude k⟩

end IU1795.Ordinary.Normalize
end
