import F223Restriction
open IU16410 IU823FO.Machine IU222FO IU223FO
open IU823FO hiding row
noncomputable section
namespace IU223FO.Fixed
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {I J F G i j k a Y W H r d U E K t v z : M.obj} {n m w b : N M}
open IU221FO IU223FO.Slice
variable {x y z₀ C₀ E₀ : Real M} {S₀ : M.obj}
open IU821FO IU222FO.Dyadic IU222FO.Decode IU222FO.CertifiedRecoding

variable {o p q u v' : Fn M} {B L R Q a₀ c v₀ h N₀ l s t₀ : N M}
variable {T U : N M}
variable {D₀ : N M → N M → Real M → N M → N M} {τ : N M → Real M → N M}
  {σ : N M → Real M → Real M} {r₀ r₁ b₀ : Real M}
variable {P R : Real M → Prop}
open IU223FO.Project

theorem recovers_charge (h : recovers Y x) : charged Y x (degree x) := by
  apply (charge_cone _ _ _).mpr
  intro k
  obtain ⟨_,⟨r,a,t⟩,q⟩ := (AE.both h k).choose
  exact q ⟨r,a,(join_l _ _).trans t⟩

theorem recovers_light (f : isMap M Y) (h : recovers Y x) : light Y x := by
  let P := fun s => Cone M (join x s) (Project.value Y x s)
  have k : Region M P := fun r => d_cone ((RV.const x).join r) (valD Y x r)
  refine ⟨P,k,?_,?_⟩
  · intro g
    obtain ⟨_,u,t⟩ := (AE.both h g).choose
    exact t u
  intro r _
  obtain ⟨B,a,t⟩ := lower_list (f (join x r))
  refine ⟨B,fun s u => ?_⟩
  obtain ⟨z,e,i⟩ := u.1
  have b : Cone M s (Project.value Y x r) := ⟨z,e.trans u.2,(join_r _ _).trans i⟩
  obtain ⟨j,l⟩ := (t s).mp b
  exact ⟨j,by rw [IU222FO.row,seq_read a j l,view_eq]⟩

theorem wide_disjoint (t : wide Y x) : ¬light Y x := by
  rintro ⟨P,p,d,z⟩
  apply d
  apply (t P p).imp
  intro r e u
  obtain ⟨B,b⟩ := z r u
  obtain ⟨s,v,w⟩ := e u B
  obtain ⟨j,a⟩ := b s v
  exact w j a

theorem recovery_iff (ad : AD M) (f : isMap M Y) (d : DiffuseLaw Y x) :
    (recovers Y x ↔ light Y x) ∧ (¬recovers Y x ↔ wide Y x) := by
  refine ⟨⟨recovers_light f,listable_recovers ad f d⟩,?_,?_⟩
  · exact (input_dichotomy ad f d).resolve_left
  exact fun w e => wide_disjoint w (recovers_light f e)

/-- The internal countable-to-one property, on an arbitrary positive
restriction that can depend on the base. Neither computability of
the inverse nor a uniformly selected enumeration is required. -/
theorem whole_iff_light (M : Model.{u}) (ad : AD M) :
    Whole M ↔ ∀ (Y : M.obj) (x : Real M), isMap M Y → DiffuseLaw Y x →
      ∃ P, Region M P ∧ ¬AE M (fun r => ¬P r) ∧
        ∀ r, P r → ∃ B : M.obj, ∀ s, P s ∧ Project.value Y x s = Project.value Y x r →
          ∃ j : N M, s = IU222FO.row M B j.v := by
  constructor
  · intro h Y x f d
    apply recovers_light f
    exact shifted_recovers ad x Y (fun e => by
      obtain ⟨y,v,u⟩ := ((diffuse_rebased ad f d).both e).choose
      exact u ((fixed_test M ad).mp h Y _ f v))
  intro h
  apply (fixed_test M ad).mpr
  intro Y x f d
  exact recovers_charge (listable_recovers ad f d (h _ _ f d))

theorem no_light_at_site (ad : AD M) (v : AtSite M I a Y i) :
    Typical M (erase M I i) (fun r => AE M (fun u =>
      let Z := inserted M I a Y i r
      let b := join (row M a i) u
      wide Z b ∧ ¬light Z b ∧ Breakdown Z b)) := by
  apply v.2.2.2.imp
  intro r _ t
  apply t.imp
  intro u h
  have q := unlisted_output ad h.1 h.2.1 h.2.2.1
  exact ⟨q,wide_disjoint q,breakdown ad (.inl ⟨_,cut_of_ad M ad⟩) h.1 h.2.1 h.2.2.1⟩

end IU223FO.Fixed
