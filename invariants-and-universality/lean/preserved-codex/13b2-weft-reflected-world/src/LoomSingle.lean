import LoomTracker
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment

def SingleRead (M : Presentation (tripleOrder W))
    (f A b π d r X Y v n p q τ : V.obj) :=
  ∀ {G} (z : Generic (tripleOrder W) G),
    let E := extension M z
    let j := checkInclusion M z
    ∃ i : Inclusion (Ext (factor_first z)) E,
      (∀ u, i.j (ck (factor_first z) u) = j.j u) ∧
      ∃ l t, FromStems i (secondFilter z) l ∧ E.mem t (C E) ∧ Captures E (j.j f) l t ∧
        Decides V j M.carrier (j.j f) t G ∧
        let B := Tracker E (j.j f) (j.j M.carrier) (j.j b) (j.j π) (j.j d) (j.j r)
          (j.j X) (j.j Y) (j.j v) (j.j n)
        (∃ K g, B K g) ∧ ∀ K g, B K g →
          (q ∈ G → E.mem t K) ∧
          (E.mem t K ↔ p ∈ G ∧ Hits V M.carrier M.edges A G) ∧
          (E.mem t K → E.mem (z.name τ) (C E) → z.name τ = E.app g t)

theorem single (M : Presentation (tripleOrder W)) (h : Numbering V B f) (τ : V.obj)
    (forms : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A U F b π d r v X Y Z, Universe V k χ H ∧
      Setup M H A U F S b π τ d r v X Y Z (missing :: forms) ∧
      (∀ x ∈ params, V.mem x A) ∧ Library W H A ∧
      ∀ p, Triple W p → V.mem p A →
        ∃ q n, Refines (tripleOrder W) q p ∧ Direct W A q ∧ V.mem n V.omega ∧ V.app b n = p ∧
          (∃ K g, Tracker V f M.carrier b π d r X Y v n K g) ∧
          SingleRead M f A b π d r X Y v n p q τ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,w,m,a,t⟩ :=
    one_setup M τ (missing :: forms) params c
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,w,m,a,?_⟩
  intro p e u
  obtain ⟨q,⟨y,s,n,k,o,_⟩,z⟩ := t _ e u
  refine ⟨q,n,s,z,k,o,tracker (openings M _) w.read.domain w.read.tags _ _ _ _ _ _,?_⟩
  intro G g E j
  have visible : Visible j (filterObj M g) G := filter_mem M g
  obtain ⟨i,i₀,r₀,x,b₀,c₀,d₀,h₀⟩ := factor_read M g (factor_tower W g visible) (h.up j)
  have ℓ := lift_map j w.read.domain
  rw [j.natural] at ℓ
  refine ⟨i,i₀,r₀,x,b₀,c₀,d₀,h₀,tracker (old_openings M j _) ℓ
    (old_real j w.read.tags) _ _ _ _ _ _,?_⟩
  intro K F y₀
  have d := tracked M w k o g c₀ h₀ y₀
  exact ⟨fun a => d.1.mpr ⟨g.weaker _ a _ s,master_hits M y g a⟩,d⟩

end IU13B2.Dyadic.InternalTree.Loom
