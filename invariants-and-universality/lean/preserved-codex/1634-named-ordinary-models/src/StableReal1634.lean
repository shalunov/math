import ToggleSupport1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {V S σ : ZFSet.{u}} {P Q R : InternalForcing M}
    (J : IsProduct P Q R) (w : IsCohen M V omega Q) {G : Set R.Conditions}

include B J in
theorem right_real (sm : S ∈ M) :
    ∃ τ ∈ M, HereditaryName R τ ∧ ∀ {G : Set R.Conditions}, Generic R G →
      val R G τ ⊆ omega ∧ Decodes Q (J.right G) S (val R G τ) := by
  let L := relation omega R.carrier (fun n r =>
    ∃ p ∈ M, ∃ q ∈ M, r = pair p q ∧ pair n q ∈ S)
  have lm : L ∈ M := B.rel B.nat R.carrier_mem (by internal_def)
  obtain ⟨τ,h⟩ := read_set R B.axioms B.nat lm
  refine ⟨τ,h.1,h.2.1,?_⟩
  intro G g
  refine ⟨fun _ t => ((h.2.2 g _).mp t).1,?_⟩
  intro n a
  rw [h.2.2 g]
  constructor
  · rintro ⟨_,r,m,k⟩
    obtain ⟨p,q,rfl⟩ := J.unpack r
    obtain ⟨_,_,_,_,_,_,e,t⟩ := rel_mem.mp k
    exact ⟨q,⟨p,m⟩,(pair_inj.mp e).2.symm ▸ t⟩
  rintro ⟨q,⟨p,m⟩,k⟩
  exact ⟨a,_,m,rel_mem.mpr ⟨a,(J.pack p q).property,_,P.down P.carrier_mem p.property,
    _,Q.down Q.carrier_mem q.property,rfl,k⟩⟩

include B J w in
theorem stable_real (d : ClosedIn P) (v : Ranked M V) (r : Ranked M Q.carrier) (g : Generic R G)
    (sm : σ ∈ M) (sn : HereditaryName R σ) (u : val R G σ ⊆ omega) :
    ∃ D, AtMost M omega D ∧ D ⊆ V ∧
      ∀ z ∈ V, z ∉ D → val R (Changed R z G) σ = val R G σ := by
  have m := (mem_extension R G _).mpr ⟨σ,sm,sn,rfl⟩
  obtain ⟨S,l,s,b,h⟩ := d.read B J g w r m
  obtain ⟨τ,t,_,e⟩ := right_real B J l
  have eq : val R G σ = val R G τ := by
    apply ZFSet.ext
    intro n
    have k (a : n ∈ omega) := (h n a).trans ((e g).2 _ a).symm
    exact ⟨fun a => (k (u a)).mp a,fun a => (k ((e g).1 a)).mpr a⟩
  obtain ⟨p,i,f⟩ := (ground_atomic_eq R B.axioms.basic g sm t).mp eq
  obtain ⟨D,m,j,k⟩ := keep_condition B J w p i
  obtain ⟨X,a,y,c⟩ := project_snd B B.omega_square B.nat r.1 ⟨l,b⟩ s
  obtain ⟨E,n,q,o⟩ := skip_countable B w v a y
  refine ⟨_,m.sum B n B.omega_square,fun _ x => (mem_union.mp x).elim (fun t => j t)
    (fun t => q t),?_⟩
  intro z b no
  have t' := changed_generic B J w v.1 (B.transitive v.1 b) g
  have i' := k z (fun t => no (mem_union.mpr (.inl t)))
  rw [(ground_atomic_eq R B.axioms.basic t' sm t).mpr ⟨_,i',f⟩,eq]
  have agree {n} (u : n ∈ omega) : n ∈ val R (Changed R z G) τ ↔ n ∈ val R G τ := by
    rw [(e t').2 n u,(e g).2 n u]
    apply exists_congr
    intro p
    apply and_congr_left
    intro s
    exact changed_right B J w p (o _ ((c _).mpr ⟨n,u,s⟩) z
      (fun t => no (mem_union.mpr (.inr t))))
  exact ZFSet.ext fun _ => ⟨fun x => (agree ((e t').1 x)).mp x,fun x => (agree ((e g).1 x)).mpr x⟩

end IU1634.Internal
