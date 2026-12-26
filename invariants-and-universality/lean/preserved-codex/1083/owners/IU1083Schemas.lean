import IU1083Truth

/-! Separation and collection in the extension, for every formula.
A single ground collection over pairs of names and conditions suffices. -/
noncomputable section
namespace IU1083

open IU1082 IUActualGroundForcing ZFSet MeasureTheory PiNat
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M N : Z} {c d : Cantor}

namespace FO
open Filter

variable {n k : ℕ} (B : Base M) (A : Cleanup B)
  {G : Set B.P.Conditions} (hg : Generic B.P G)

theorem indexed (φ : Form n) (C O p : Fin k) (f : Env k → Env n)
    (h : ∀ i, ∃ j, ∀ e, f e i = e j) :
    D (fun M e => force M (e C) (e O) φ (f e) (e p)) := by
  choose t ht using h
  have he : f = fun e i => e (t i) := funext fun _ => funext fun i => ht i _
  rw [he]
  exact formula φ _ _ _ _

def children (a : Z) : Z := sUnion (sUnion a)
theorem child_mem {a : Z} (ha : a ∈ M) (L : GroundBase M) : children a ∈ M :=
  L.sUnion (L.sUnion ha)

def clause (M C O τ : Z) (φ : Form (n+1)) (e : Env n) (z : Z) : Prop :=
  ∃ x ∈ M, ∃ p ∈ M, z = pair x p ∧ DecisionFormula.Member M C O p x τ ∧
    force M C O φ (Fin.cons x e) p

def cut (τ : Z) (φ : Form (n+1)) (e : Env n) (M : Z) : Z :=
  (prod (children τ) words).sep (clause M words order τ φ e)

def Cut (φ : Form (n+1)) (M : Z) := ∀ τ ∈ M, ∀ e, In M e → cut τ φ e M ∈ M

theorem cut_mem (φ : Form (n+1)) : ∀ᶠ M in finiteZFC, Base M → Cut φ M := by
  have h : D (fun (M : Z) (a : Env (n+4)) => clause M (a (Fin.succ 0))
      (a (Fin.succ (Fin.succ 0))) (a (Fin.succ (Fin.succ (Fin.succ 0)))) φ
      (fun i => a i.succ.succ.succ.succ) (a 0)) := by
    unfold clause
    apply D.ex
    apply D.ex
    apply D.conj
    · apply D.pairEq
    apply D.conj
    · apply D.member
    apply indexed
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨Fin.succ 0,fun _ => rfl⟩
    | succ j => exact ⟨j.succ.succ.succ.succ.succ.succ,fun _ => rfl⟩
  filter_upwards [sep h] with M hM B τ hτ e he
  have L := (B.model.checkFragment B.P).toGroundBase
  have k := hM B _ (((he.push hτ).push B.order_in).push B.nodes_in)
    _ (L.prod (child_mem hτ L) B.nodes_in)
  unfold cut
  simpa only [Fin.cons_succ,Fin.cons_zero] using k

include B A hg in
theorem cut_exact {τ} (hτ : τ ∈ M) (φ : Form (n+1)) (T : Need φ M) {e : Env n} (he : In M e) :
    val B.P G (cut τ φ e M) = (val B.P G τ).sep
      (fun z => sat (extension B.P G) φ (Fin.cons z (envVal B G e))) := by
  apply ZFSet.ext
  intro z
  rw [mem_val,mem_sep]
  constructor
  · rintro ⟨x,p,h,hp,rfl⟩
    obtain ⟨sub,u,_,q,_,r,hx,k⟩ := mem_sep.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    have hm := B.P.down (child_mem hτ (B.model.checkFragment B.P).toGroundBase)
      (pair_mem_prod.mp sub).1
    have l := (truth B A hg φ T _ (he.push hm)).mpr ⟨p,hp,k⟩
    rw [env_cons] at l
    exact ⟨(ground_atomic_mem B.P B.model hg hm hτ).mpr
      ⟨p,hp,(DecisionFormula.member_iff B.P (B.model.eqFragment B.P) p hm hτ).mp hx⟩,l⟩
  · rintro ⟨hz,k⟩
    obtain ⟨x,p',hs,_,rfl⟩ := (mem_val ..).mp hz
    have hm := B.P.child_mem hτ hs
    rw [← env_cons] at k
    obtain ⟨p,hp,t⟩ := (truth B A hg φ T _ (he.push hm)).mp k
    obtain ⟨q,hq,r⟩ := (ground_atomic_mem B.P B.model hg hm hτ).mp hz
    obtain ⟨s,hs',u,v⟩ := hg.directed hp hq
    exact ⟨x,s,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨child_bound hs,s.property⟩,_,hm,_,
      B.P.down B.P.carrier_mem s.property,rfl,
      (DecisionFormula.member_iff B.P (B.model.eqFragment B.P) s hm hτ).mpr
        (atomicForcesMem_mono v r),mono B φ _ (he.push hm) u t⟩,hs',rfl⟩

theorem name_env {f : Env n} (hf : In (extension B.P G) f) :
    ∃ e, In M e ∧ envVal B G e = f := by
  choose e he using fun i => (mem_extension ..).mp (hf i)
  exact ⟨e,fun i => (he i).1,funext fun i => (he i).2.2.symm⟩

include A hg in
theorem separation (φ : Form (n+1)) (T : Need φ M) (K : Cut φ M) (f : Env n) (hf : In (extension B.P G) f)
    (x : Z) (hx : x ∈ extension B.P G) :
    x.sep (fun z => sat (extension B.P G) φ (Fin.cons z f)) ∈ extension B.P G := by
  obtain ⟨τ,hτ,_,rfl⟩ := (mem_extension ..).mp hx
  obtain ⟨e,he,rfl⟩ := name_env B hf
  rw [← cut_exact B A hg hτ φ T he]
  exact val_mem B A G (K τ hτ e he)

def instanceAt (M C O : Z) (φ : Form (n+2)) (e : Env n) (t y : Z) : Prop :=
  ∃ x ∈ M, ∃ p ∈ M, t = pair x p ∧ force M C O φ (Fin.cons y (Fin.cons x e)) p

def Bound (φ : Form (n+2)) (M : Z) := ∀ e, In M e → ∀ X ∈ M,
    ∃ Y ∈ M, ∀ t ∈ X, (∃ y ∈ M, instanceAt M words order φ e t y) →
      ∃ y ∈ Y, instanceAt M words order φ e t y

theorem bound (φ : Form (n+2)) : ∀ᶠ M in finiteZFC, Base M → Bound φ M := by
  have h : D (fun (M : Z) (a : Env (n+4)) => instanceAt M (a (Fin.succ (Fin.succ 0)))
      (a (Fin.succ (Fin.succ (Fin.succ 0)))) φ
      (fun i => a i.succ.succ.succ.succ) (a (Fin.succ 0)) (a 0)) := by
    unfold instanceAt
    apply D.ex
    apply D.ex
    apply D.conj
    · apply D.pairEq
    apply indexed
    intro i
    cases i using Fin.cases with
    | zero => exact ⟨Fin.succ (Fin.succ 0),fun _ => rfl⟩
    | succ j =>
      cases j using Fin.cases with
      | zero => exact ⟨Fin.succ 0,fun _ => rfl⟩
      | succ l => exact ⟨l.succ.succ.succ.succ.succ.succ,fun _ => rfl⟩
  obtain ⟨ψ,k⟩ := h
  filter_upwards [instance_holds (.coll ψ)] with M hM B e he X hX
  have hv := (he.push B.order_in).push B.nodes_in
  obtain ⟨Y,hY,b⟩ := hM _ hv X hX
  refine ⟨Y,hY,fun t ht => ?_⟩
  have ht' := B.P.down hX ht
  have iff (y : Z) (hy : y ∈ M) := k M B _ ((hv.push ht').push hy)
  simp only [Fin.cons_zero,Fin.cons_succ] at iff
  rintro ⟨y,hy,hy'⟩
  obtain ⟨w,hw,hw'⟩ := b t ht ⟨y,hy,(iff y hy).mpr hy'⟩
  exact ⟨w,hw,(iff _ (B.P.down hY hw)).mp hw'⟩

include A hg in
theorem collection (φ : Form (n+2)) (T : Need φ M) (K : Bound φ M) (f : Env n) (hf : In (extension B.P G) f)
    (x : Z) (hx : x ∈ extension B.P G) :
    ∃ y ∈ extension B.P G, ∀ z ∈ x,
      (∃ w ∈ extension B.P G, sat (extension B.P G) φ (Fin.cons w (Fin.cons z f))) →
      ∃ w ∈ y, sat (extension B.P G) φ (Fin.cons w (Fin.cons z f)) := by
  obtain ⟨τ,hτ,_,rfl⟩ := (mem_extension ..).mp hx
  obtain ⟨e,he,rfl⟩ := name_env B hf
  have L := (B.model.checkFragment B.P).toGroundBase
  obtain ⟨Y,hY,h⟩ := K _ he _ (L.prod (child_mem hτ L) B.nodes_in)
  refine ⟨_,val_mem B A G (L.prod hY B.nodes_in),?_⟩
  rintro z hz ⟨w,hw,t⟩
  obtain ⟨σ,p,hs,_,rfl⟩ := (mem_val ..).mp hz
  obtain ⟨ρ,hρ,_,rfl⟩ := (mem_extension ..).mp hw
  have hσ := B.P.child_mem hτ hs
  rw [← env_cons,← env_cons] at t
  obtain ⟨q,hq,k⟩ := (truth B A hg φ T _ ((he.push hσ).push hρ)).mp t
  obtain ⟨ν,hν,_,_,_,_,eq,l⟩ := h _ (pair_mem_prod.mpr ⟨child_bound hs,q.property⟩)
    ⟨ρ,hρ,_,hσ,_,B.P.down B.P.carrier_mem q.property,rfl,k⟩
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  have hv := (truth B A hg φ T _ ((he.push hσ).push (B.P.down hY hν))).mpr ⟨q,hq,l⟩
  rw [env_cons,env_cons] at hv
  exact ⟨_,(mem_val ..).mpr ⟨ν,q,pair_mem_prod.mpr ⟨hν,q.property⟩,hq,rfl⟩,hv⟩

end FO

end IU1083
