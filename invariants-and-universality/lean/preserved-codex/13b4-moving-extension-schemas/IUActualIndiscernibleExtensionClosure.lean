import IUActualIndiscernibleForcingTransfer

/-!
# Relative definability inside the actual generic extension

Build a name for each definable subset by separating pairs of entry
names and stronger conditions in the original ground. Quantifiers in a
definition over a member are then relativized to that exact member.
-/

noncomputable section
namespace IU.CardinalFoundation.Relative.Internal.Forcing
open FirstOrder FirstOrder.Language IUActualGroundForcing Mark IndiscernibleClub
universe u
attribute [local instance] structureOnX

variable {W : World.{u}} (P : InternalForcing W.X) {n : ℕ}
    (t d : W.X) (v : Val (Fin n) W) (φ : language.Formula (Fin (n+1)))

def Selected (z : ZFSet.{u}) :=
  ∃ (x : W.X) (p r : P.Conditions), z = ZFSet.pair x.val p.val ∧
    ZFSet.pair x.val r.val ∈ d.val ∧ P.le p r ∧
    atP P t (Fin.cons x v) default (forces φ) p

theorem select_set : ∃ s : W.X, ∀ z : ZFSet.{u}, z ∈ s.val ↔ Selected P t d v φ z := by
  let I := Fin (n+5)
  let J := I ⊕ Fin 1
  let K := J ⊕ Fin 1
  let L := K ⊕ Fin 1
  let lift (i : I) : L := .inl (.inl (.inl i))
  let vars (j : Fin n) : L := lift j.succ.succ.succ.succ.succ
  let xx : L := .inl (.inl (.inr 0))
  let pp : L := .inl (.inr 0)
  let rr : L := .inr 0
  have f := DF.var.{u} (I := L)
  have tests := express.{u} φ (lift 1) (lift 2) (lift 3) (Fin.cons xx vars) Fin.elim0 pp
  have read := ((f pp).mem (f (lift 1))).and (((f rr).mem (f (lift 1))).and
    (((f (lift 0)).eq ((f xx).pair (f pp))).and
    ((((f xx).pair (f rr)).mem (f (lift 4))).and
    ((((f pp).pair (f rr)).mem (f (lift 2))).and tests))))
  obtain ⟨ψ,hψ⟩ := read.ex.ex.ex
  let l : Val (Fin (n+4)) W := Fin.cons ⟨_,P.carrier_mem⟩ (Fin.cons ⟨_,P.order_mem⟩
    (Fin.cons t (Fin.cons d v)))
  have spec (z : W.X) : ψ.Realize (Fin.cons z l) ↔ Selected P t d v φ z.val := by
    refine (hψ W _).trans ?_
    let env (x p r : W.X) : Val L W := Sum.elim (Sum.elim
      (Sum.elim (Fin.cons z l) (fun _ => x)) (fun _ => p)) (fun _ => r)
    have eq (x p r : W.X) : env x p r ∘ Fin.cons xx vars = Fin.cons x v := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => simp only [Function.comp_apply,Fin.cons_succ,vars,lift,env,Sum.elim_inl,l]
    have ew (x p r : W.X) : env x p r ∘ (Fin.elim0 : Fin 0 → L) = default :=
      Subsingleton.elim _ _
    change (∃ x p r : W.X, p.val ∈ P.carrier ∧ r.val ∈ P.carrier ∧
      z.val = ZFSet.pair x.val p.val ∧ ZFSet.pair x.val r.val ∈ d.val ∧
      ZFSet.pair p.val r.val ∈ P.orderCode ∧
      forces φ W ⟨_,P.carrier_mem⟩ ⟨_,P.order_mem⟩ t (env x p r ∘ Fin.cons xx vars)
        (env x p r ∘ Fin.elim0) p) ↔ _
    simp only [eq,ew]
    constructor
    · rintro ⟨x,p,r,hp,hr,h⟩
      exact ⟨x,⟨_,hp⟩,⟨_,hr⟩,h⟩
    · rintro ⟨x,p,r,h⟩
      exact ⟨x,cond P p,cond P r,p.property,r.property,h⟩
  obtain ⟨s,hs⟩ := W.H.separation W.inc W.good W.bound W.small
    ⟨_,W.product (W.big (W.big d.property)) P.carrier_mem⟩ l ψ
  refine ⟨s,fun z => ⟨fun hz => (spec ⟨_,W.tr.mem_trans hz s.property⟩).mp
    ((hs _).mp hz).2,?_⟩⟩
  rintro h
  obtain ⟨x,p,r,e,hx,t₁⟩ := h
  subst z
  exact (hs ⟨_,W.pair x.property (cond P p).property⟩).mpr
    ⟨ZFSet.pair_mem_prod.mpr ⟨child_bound hx,p.property⟩,(spec _).mpr ⟨x,p,r,rfl,hx,t₁⟩⟩

variable (G : Set P.Conditions) (hG : Generic P G)
include hG in
theorem separation (hd : HereditaryName P d.val) (u : Fin n → ↥(extension P G))
    (hu : ∀ i, (u i).val = val P G (v i).val) :
    ∃ y ∈ extension P G, ∀ x : extension P G, x.val ∈ y ↔
      x.val ∈ val P G d.val ∧ @Formula.Realize language _
        (structureOn (val P G t.val) (extension P G)) _ φ (Fin.cons x u) := by
  obtain ⟨s,hs⟩ := select_set P t d v φ
  have hn : HereditaryName P s.val := by
    apply (hereditaryName_iff P s.val).mpr
    intro z hz
    obtain ⟨x,p,r,e,hx,_⟩ := (hs z).mp hz
    exact ⟨x.val,p,e,hereditary_child P hd hx⟩
  refine ⟨_,(mem_extension P G _).mpr ⟨_,s.property,hn,rfl⟩,fun x => ?_⟩
  have test (y : W.X) (e : x.val = val P G y.val) :=
    truth P G t (Fin.cons y v) default hG φ (Fin.cons x u) default (by
      intro i
      cases i using Fin.cases with
      | zero => exact e
      | succ i => simp only [Fin.cons_succ]; exact hu i) (fun j => Fin.elim0 j)
  rw [mem_val,mem_val]
  constructor
  · rintro ⟨z,p,hz,hp,e⟩
    obtain ⟨y,q,r,e',hy,hqr,h⟩ := (hs _).mp hz
    obtain ⟨rfl,eq⟩ := ZFSet.pair_inj.mp e'
    have pq : p = q := Subtype.ext eq
    subst q
    exact ⟨⟨_,r,hy,hG.upward hp hqr,e⟩,(test y e).mpr ⟨p,hp,h⟩⟩
  · rintro ⟨⟨z,r,hz,hr,e⟩,h⟩
    let y : W.X := ⟨_,P.child_mem d.property hz⟩
    obtain ⟨p,hp,hf⟩ := (test y e).mp h
    obtain ⟨q,hq,qp,qr⟩ := hG.directed hp hr
    exact ⟨z,q,(hs _).mpr ⟨y,q,r,rfl,hz,qr,stable P t (Fin.cons y v) default φ qp hf⟩,hq,e⟩

include hG in
theorem extension_separation {D A : ZFSet.{u}} (hd : D ∈ extension P G) (ha : A ∈ extension P G)
    (u : Fin n → ↥(extension P G)) :
    ∃ y ∈ extension P G, ∀ x : extension P G, x.val ∈ y ↔ x.val ∈ D ∧
      @Formula.Realize language _ (structureOn A (extension P G)) _ φ (Fin.cons x u) := by
  obtain ⟨t,ht,_,rfl⟩ := (mem_extension P G _).mp ha
  obtain ⟨d,hdx,hn,rfl⟩ := (mem_extension P G _).mp hd
  choose q hq hq' e using fun j => (mem_extension P G _).mp (u j).property
  exact separation P ⟨_,ht⟩ ⟨_,hdx⟩ (fun i => ⟨_,hq i⟩) φ G hG hn u e

def memberDomain : language.Formula (Fin 2) := Relations.formula₁ Rel.pred (.var 0)

private theorem member_read {A D X : ZFSet.{u}} (hA : A ∈ X) (sub : D ⊆ X)
    (v : Fin (n+1) → ↥D) :
    @Formula.Realize language _ (structureOn D X) _ (restrictTo memberDomain φ)
      (Fin.cons ⟨_,hA⟩ (inclusion sub ∘ v)) ↔
      @Formula.Realize language _ (structureOn A D) _ φ v := by
  let x : X := ⟨_,hA⟩
  have eq : inner D X memberDomain x = D := by
    apply ZFSet.ext
    intro y
    have t (h : y ∈ X) : y ∈ inner D X memberDomain x ↔ y ∈ D :=
      inner_spec D X memberDomain x ⟨_,h⟩
    exact ⟨fun h => (t (ZFSet.sep_subset h)).mp h,fun h => (t (sub h)).mpr h⟩
  have aux (Z : ZFSet.{u}) (e : inner D X memberDomain x = Z) (s : Z ⊆ X)
      (w : Fin (n+1) → ↥Z) :
      @Formula.Realize language _ (structureOn D X) _ (restrictTo memberDomain φ)
        (Fin.cons x (inclusion s ∘ w)) ↔
        @Formula.Realize language _ (structureOn A Z) _ φ w := by
    subst Z
    exact restriction_formula memberDomain x φ w
  exact aux _ eq sub v

include hG in
/-- The actual successor operation is closed element by element in the
generic extension, for every domain and independent predicate in it. -/
theorem extension_def {D A y : ZFSet.{u}} (hd : D ∈ extension P G)
    (ha : A ∈ extension P G) (defn : DefinableOver A D y) : y ∈ extension P G := by
  obtain ⟨sub,m,ψ,p,hψ⟩ := defn
  let s : D ⊆ extension P G := fun _ h => extension_transitive P G hd h
  let swap : Fin (m+2) → Fin (m+2) := Fin.cons 1 (Fin.cons 0 (fun j : Fin m => j.succ.succ))
  let χ := Formula.relabel swap (restrictTo memberDomain ψ)
  let x : extension P G := ⟨_,ha⟩
  let w := Fin.cons (α := fun _ => ↥(extension P G)) x (inclusion s ∘ p)
  obtain ⟨b,hb,h⟩ := extension_separation P χ G hG hd hd w
  have spec (z : D) : (inclusion s z).val ∈ b ↔ z.val ∈ y := by
    refine (h (inclusion s z)).trans ((and_iff_right z.property).trans ?_)
    let := structureOn D (extension P G)
    have e : Fin.cons (α := fun _ => ↥(extension P G)) (inclusion s z) w ∘ swap =
        Fin.cons x (inclusion s ∘ Fin.cons z p) := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ i => simp only [Function.comp_apply,swap,w,Fin.cons_succ]
    unfold χ
    rw [Formula.realize_relabel,e]
    exact (member_read ψ ha s (Fin.cons z p)).trans (hψ z).symm
  have eq : b = y := by
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      let z' : extension P G := ⟨_,extension_transitive P G hb hz⟩
      exact (spec ⟨_,((h z').mp hz).1⟩).mp hz
    · exact fun hz => (spec ⟨_,sub hz⟩).mpr hz
  exact eq ▸ hb

include hG in
theorem extension_successor {A : ZFSet.{u}} (ha : A ∈ extension P G)
    {i : Ordinal.{u}} (hi : W.level A i ∈ extension P G) :
    W.level A (i+1) ⊆ extension P G :=
  fun _ hy => extension_def P G hG hi ha ((W.H.succ _ _ _).mp hy)

end IU.CardinalFoundation.Relative.Internal.Forcing
