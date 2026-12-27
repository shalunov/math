import YuChartsU

open IU16410 IU823FO IU821FO IU8111 IU8111DC
noncomputable section
namespace IU8114.Transport
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5200
variable {Γ : Type u} {A : Ctx M Γ} {C : Chart M} {B : Basis C}
variable {P Q : M.obj → Prop} {x y : M.obj → Real M}
variable {i j : Γ → N M} {a : Γ → M.obj}

theorem degree_instance (dc : DC M) :
    ∃ E, (allReals dc).CBER E ∧
      ∀ r s : Real M, M.mem (M.ordered r.v s.v) E ↔ degree r = degree s := by
  let R := M.power M.omega
  let Q := fun z => ∃ r s : Real M, z = M.ordered r.v s.v ∧ degree r = degree s
  have d : D (base M) Q := by
    apply D.exR; apply D.exR
    let r := (RV.view (V.last (base M))).up
    let s := RV.view (V.last (base M).up)
    exact ((V.root M).up.up.eq (r.v.ord s.v)).and ((V.degree r).eq (V.degree s))
  obtain ⟨E,h⟩ := sep (M.power (M.power R)) d
  have u (z) : M.mem z E ↔ Q z := by
    rw [h]
    refine ⟨And.right,fun t => ⟨?_,t⟩⟩
    obtain ⟨a,b,rfl,_⟩ := t
    exact pair_bound ((M.power_spec _ _).mpr a.sub) ((M.power_spec _ _).mpr b.sub)
  have e (r s : Real M) : M.mem (M.ordered r.v s.v) E ↔ degree r = degree s := by
    refine (u _).trans ⟨?_,fun a => ⟨r,s,rfl,a⟩⟩
    rintro ⟨x,y,v,q⟩
    obtain ⟨a,b⟩ := op_inj (M:=M) v
    rwa [Real.ext a,Real.ext b]
  have t (r s : Real M) := (all_related dc E r s).trans (e r s)
  refine ⟨E,⟨?_,?_,?_,?_,coded_congr _ (degree_code dc) (fun p => t p.1 p.2),
    fun r => countable_class r (fun s => (t r s).mp)⟩,e⟩
  · intro z m
    obtain ⟨a,b,rfl,_⟩ := (u _).mp m
    exact ⟨_,_,(M.power_spec _ _).mpr a.sub,(M.power_spec _ _).mpr b.sub,rfl⟩
  · intro a m
    let r : Real M := ⟨a,(M.power_spec _ _).mp m⟩
    exact (e r r).mpr rfl
  · intro a b p
    obtain ⟨r,s,v,m⟩ := (u _).mp p
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) v
    exact (e s r).mpr m.symm
  intro a b c p q
  obtain ⟨r,s,v,m⟩ := (u _).mp p
  obtain ⟨rfl,rfl⟩ := op_inj (M:=M) v
  obtain ⟨x,y,w,l⟩ := (u _).mp q
  obtain ⟨b,rfl⟩ := op_inj (M:=M) w
  exact (e r y).mpr (m.trans ((congrArg degree (Real.ext b)).trans l))

theorem random_instance (dc : DC M) :
    ∃ P, (allReals dc).PositiveField P ∧
      ∀ r s : Real M, M.mem (M.ordered r.v s.v) P ↔ MartinLof r s := by
  obtain ⟨P,u,t,_⟩ := random_pairs M
  refine ⟨P,⟨?_,?_,?_⟩,t⟩
  · intro z p
    obtain ⟨x,y,rfl,_⟩ := (u z).mp p
    exact ⟨x.v,(M.power_spec _ _).mpr x.sub,y,rfl⟩
  · apply coded_congr _ ((coded_iff_evaluation _ _).mpr (relative_codes dc).1)
    exact fun p => (all_section dc _ _ _).trans (t _ _)
  intro a h
  let x : Real M := ⟨a,(M.power_spec _ _).mp h⟩
  intro z
  apply positive_random x
  intro n
  obtain ⟨U,b,w⟩ := z n
  exact ⟨U,b,fun y p => w y ((t x y).mpr p)⟩

theorem U_implies_Y (dc : DC M) (u : Uniform M) : Yu M := by
  obtain ⟨E,d,h⟩ := degree_instance dc
  obtain ⟨P,t,r⟩ := random_instance dc
  obtain ⟨v,m,_,p,q⟩ := u (allReals dc) E P d t
  refine ⟨v,m,fun a b g => ?_,fun a => ?_⟩
  · have w := q a.v b.v ((M.power_spec _ _).mpr a.sub) ((M.power_spec _ _).mpr b.sub)
      ((h a b).mpr g)
    simpa only [allReals,view_eq] using w
  have w := p a.v ((M.power_spec _ _).mpr a.sub)
  apply (r _ _).mp
  simpa only [allReals,view_eq] using w

end IU8114.Transport
