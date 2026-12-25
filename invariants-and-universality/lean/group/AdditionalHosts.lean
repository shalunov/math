import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.LinearAlgebra.Multilinear.DFinsupp
import Mathlib.Algebra.Group.TransferInstance
import GroupUniversality
import Mathlib.LinearAlgebra.Multilinear.Finsupp
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-! # An additional range of host cardinals (uni:more) -/

section
open Function Cardinal
namespace IU.More
universe u

structure Sig where
  S : Type u
  F : Type u
  r : F → ℕ
  pos : ∀ f, 0 < r f
  I : (f : F) → Fin (r f) → S
  o : F → S

variable (P : Sig.{u})

abbrev Ops (X : P.S → Type u) [∀ s, AddCommGroup (X s)] :=
  ∀ f : P.F, MultilinearMap ℤ (fun i => X (P.I f i)) (X (P.o f))

def Into {X Y : P.S → Type u} [∀ s, AddCommGroup (X s)] [∀ s, AddCommGroup (Y s)]
    (T : Ops P X) (U : Ops P Y) : Prop :=
  ∃ e : ∀ s, X s →ₗ[ℤ] Y s, (∀ s, Injective (e s)) ∧
    ∀ f (x : ∀ i, X (P.I f i)), U f (fun i => e (P.I f i) (x i)) = e (P.o f) (T f x)

def FamilyHost (a κ : Cardinal.{u}) : Prop :=
  ∃ (Y : P.S → Type u) (_ : ∀ s, AddCommGroup (Y s)) (U : Ops P Y), (∀ s, #(Y s) ≤ κ) ∧
    ∀ (X : P.S → Type u) [∀ s, AddCommGroup (X s)], (∀ s, #(X s) ≤ a) →
      ∀ T : Ops P X, Into P T U

def CommonHost (κ : Cardinal.{u}) : Prop :=
  ∀ (D : P.S → Type u) [∀ s, AddCommGroup (D s)] (T : Ops P D),
    ∃ (Y : P.S → Type u) (_ : ∀ s, AddCommGroup (Y s)) (U : Ops P Y), (∀ s, #(Y s) ≤ κ) ∧
      ∀ (X : P.S → Type u) [∀ s, AddCommGroup (X s)], (∀ s, #(X s) ≤ κ) →
        ∀ V : Ops P X, Into P V T → Into P V U

end IU.More
end

section
namespace IU.More
universe u

theorem sumOp {J : Type u} [DecidableEq J] {r : ℕ} (hr : 0 < r)
    {X : Fin r → J → Type u} {Y : J → Type u}
    [∀ i j, AddCommGroup (X i j)] [∀ j, AddCommGroup (Y j)]
    (F : ∀ j, MultilinearMap ℤ (fun i => X i j) (Y j)) :
    ∃ T : MultilinearMap ℤ (fun i => Π₀ j, X i j) (Π₀ j, Y j),
      (∀ x j, T x j = F j (fun i => x i j)) ∧
      ∀ j (x : ∀ i, X i j), T (fun i => DFinsupp.single j (x i)) = DFinsupp.single j (F j x) := by
  let k : Fin r := ⟨0, hr⟩
  let p (j : J) : MultilinearMap ℤ (fun i => Π₀ j, X i j) (Y j) :=
    (F j).compLinearMap fun _ => DFinsupp.lapply j
  let T : MultilinearMap ℤ (fun i => Π₀ j, X i j) (Π₀ j, Y j) := {
    toFun x := ⟨fun j => p j x, (x k).support'.map fun s =>
      ⟨s.val, fun j => (s.prop j).imp_right ((F j).map_coord_zero (m := fun i => x i j) k)⟩⟩
    map_update_add' m i x y := DFinsupp.ext fun j => (p j).map_update_add m i x y
    map_update_smul' m i c x := DFinsupp.ext fun j => (p j).map_update_smul m i c x }
  have h (x : ∀ i, Π₀ j, X i j) (j : J) : T x j = F j (fun i => x i j) := rfl
  refine ⟨T, h, fun j x => DFinsupp.ext fun l => ?_⟩
  rw [h]
  obtain rfl | hl := eq_or_ne l j
  · simp only [DFinsupp.single_eq_same]
  · rw [DFinsupp.single_eq_of_ne hl]
    exact (F l).map_coord_zero k (DFinsupp.single_eq_of_ne hl)

#print axioms sumOp
end IU.More
end

section
open Cardinal Function
namespace IU.More
universe u

private structure Rep (P : Sig.{u}) (W : Type u) where
  A : P.S → Set W
  G : ∀ s, AddCommGroup (A s)
  op : @Ops P (fun s => A s) G

theorem moreFamilies (P : Sig.{u}) {a κ : Cardinal.{u}} (ha : a ≤ κ)
    (h : CommonHost P κ) : FamilyHost P a κ := by
  classical
  let J := Rep P a.out
  let C (s : P.S) (j : J) : Type u := j.A s
  let _ (s : P.S) (j : J) : AddCommGroup (C s j) := j.G s
  let D (s : P.S) := Π₀ j : J, C s j
  choose T _hT hT using fun f : P.F =>
    sumOp (P.pos f) (X := fun i => C (P.I f i)) (Y := C (P.o f)) (fun j => j.op f)
  obtain ⟨Y,g,U,hY,hU⟩ := h D T
  refine ⟨Y,g,U,hY, fun X _ hX V => hU X (fun s => (hX s).trans ha) V ?_⟩
  let i (s : P.S) : X s ↪ a.out :=
    ((le_def _ _).mp ((hX s).trans_eq (mk_out a).symm)).some
  let c (s : P.S) := Set.range (i s)
  let d (s : P.S) := (Equiv.ofInjective (i s) (i s).injective).symm
  let _ (s : P.S) : AddCommGroup (c s) := (d s).addCommGroup
  let m (s : P.S) : X s ≃ₗ[ℤ] (c s) := (d s).addEquiv.toIntLinearEquiv.symm
  let j : J := ⟨c, inferInstance, fun f => (m (P.o f)).toLinearMap.compMultilinearMap
    ((V f).compLinearMap fun l => (m (P.I f l)).symm.toLinearMap)⟩
  let e (s : P.S) : X s →ₗ[ℤ] D s :=
    (DFinsupp.lsingle (M := C s) j).comp (m s).toLinearMap
  refine ⟨e, fun s => (DFinsupp.single_injective (β := C s) (i := j)).comp (m s).injective,
    fun f x => ?_⟩
  have hj : j.op f (fun l => m (P.I f l) (x l)) = m (P.o f) (V f x) := by
    change m (P.o f) (V f (fun l => (m (P.I f l)).symm (m (P.I f l) (x l)))) = _
    simp only [LinearEquiv.symm_apply_apply]
  exact (hT f j (fun l => m (P.I f l) (x l))).trans (congrArg (DFinsupp.single j) hj)

#print axioms moreFamilies
end IU.More
end

section
open FirstOrder FirstOrder.Language Function Cardinal InvariantsUniversality.ModelHistory
open scoped FirstOrder Cardinal

namespace IU.More
universe u

/-- Preserve all function values that lie in the chosen small subset. -/
theorem smallPartial {L : Language.{u,u}} {A N : Type u} [L.Structure A] [L.Structure N]
    {κ : Cardinal.{u}} (hk : ℵ₀ ≤ κ) (hL : L.card ≤ κ)
    (hu : ∀ M : (L.completeTheory A).ModelType.{u,u,u}, #M ≤ κ → Nonempty (M ↪ₑ[L] N))
    {V : Type u} [Nonempty V] (i : V → A) (hi : Injective i) (hv : #V ≤ κ) :
    ∃ e : V → N, Injective e ∧ ∀ {n : ℕ} (f : L.Functions n) (x : Fin n → V) (y : V),
      Structure.funMap (L := L) f (i ∘ x) = i y →
      Structure.funMap (L := L) f (e ∘ x) = e y := by
  obtain ⟨S,hS,hcard⟩ := small_model_containing (L := L) hk hL (Set.range i)
    (Cardinal.mk_range_le.trans hv)
  let j (x : V) : S := ⟨i x, hS ⟨x,rfl⟩⟩
  have : Nonempty S := Nonempty.map j inferInstance
  have : S ⊨ L.completeTheory A := (S.subtype.theory_model_iff _).mpr inferInstance
  obtain ⟨e⟩ := hu (Theory.ModelType.of (L.completeTheory A) S) hcard
  let m : S ↪ₑ[L] N := e
  refine ⟨m ∘ j, m.injective.comp (fun _ _ h => hi (congrArg Subtype.val h)), ?_⟩
  intro n f x y h
  have hj : Structure.funMap (L := L) f (j ∘ x) = j y := Subtype.ext h
  exact (m.map_fun f (j ∘ x)).symm.trans (congrArg m hj)

#print axioms smallPartial
end IU.More
end

section
open Function Set Cardinal FirstOrder FirstOrder.Language InvariantsUniversality.ModelHistory
open scoped FirstOrder Cardinal
namespace IU.More.Sig
noncomputable section
universe u

inductive Sym (P : Sig.{u}) : ℕ → Type u where
  | tag (s : P.S) : Sym P 1
  | zero (s : P.S) : Sym P 0
  | neg (s : P.S) : Sym P 1
  | plus (s : P.S) : Sym P 2
  | op (f : P.F) : Sym P (P.r f)

abbrev L (P : Sig.{u}) : Language.{u,u} := ⟨Sym P,fun _ => PEmpty⟩

variable (P : Sig.{u})

theorem count [Countable P.S] [Countable P.F] {κ : Cardinal.{u}} (hk : ℵ₀ < κ) :
    P.L.card < κ := by
  let d : P.S ⊕ P.S ⊕ P.S ⊕ P.S ⊕ P.F → Σ n, Sym P n
    | .inl s => ⟨_, .tag s⟩
    | .inr (.inl s) => ⟨_, .zero s⟩
    | .inr (.inr (.inl s)) => ⟨_, .neg s⟩
    | .inr (.inr (.inr (.inl s))) => ⟨_, .plus s⟩
    | .inr (.inr (.inr (.inr f))) => ⟨_, .op f⟩
  have : Countable (Σ n, Sym P n) := by
    apply Surjective.countable (f := d)
    rintro ⟨_,t⟩
    cases t with
    | tag s => exact ⟨.inl s,rfl⟩
    | zero s => exact ⟨.inr (.inl s),rfl⟩
    | neg s => exact ⟨.inr (.inr (.inl s)),rfl⟩
    | plus s => exact ⟨.inr (.inr (.inr (.inl s))),rfl⟩
    | op f => exact ⟨.inr (.inr (.inr (.inr f))),rfl⟩
  rw [Language.card_eq_card_functions_add_card_relations]
  simp only [Cardinal.lift_id,← Cardinal.mk_sigma]
  change #(Σ n, Sym P n) + #(Σ _ : ℕ, PEmpty.{u+1}) < κ
  exact Cardinal.add_lt_of_lt hk.le (mk_le_aleph0.trans_lt hk) (mk_le_aleph0.trans_lt hk)

variable {D : P.S → Type u} [∀ s, AddCommGroup (D s)]

def get (s : P.S) : (Σ s, D s) → D s := invFun (Sigma.mk s)

theorem get_put (s : P.S) (x : D s) : P.get s (Sigma.mk s x) = x :=
  leftInverse_invFun sigma_mk_injective x

variable (T : Ops P D)
@[instance_reducible] def tagged : P.L.Structure (Σ s, D s) where
  funMap := fun {_} f x => match f with
    | .tag s => ⟨s, P.get s (x 0)⟩
    | .zero s => ⟨s, 0⟩
    | .neg s => ⟨s, -P.get s (x 0)⟩
    | .plus s => ⟨s, P.get s (x 0) + P.get s (x 1)⟩
    | .op f => ⟨P.o f, T f (fun i => P.get (P.I f i) (x i))⟩
  RelMap := fun {_} r _ => PEmpty.elim r

variable {M : Type u} [P.L.Structure M]
def p (s : P.S) (a : M) : M := Structure.funMap (L := P.L) (.tag s) (fun _ => a)
def z (s : P.S) : M := P.p s (Structure.funMap (L := P.L) (.zero s) Fin.elim0)
def n (s : P.S) (a : M) : M := P.p s (Structure.funMap (L := P.L) (.neg s) (fun _ => a))
def b (s : P.S) (a c : M) : M := P.p s (Structure.funMap (L := P.L) (.plus s) ![a,c])
def t (f : P.F) (x : Fin (P.r f) → M) : M := P.p (P.o f) (Structure.funMap (L := P.L) (.op f) x)

variable {V : Type}
local instance termStructure : P.L.Structure (P.L.Term V) where
  funMap := Term.func
  RelMap := fun {_} r _ => PEmpty.elim r

theorem rp (v : V → M) (s : P.S) (x : P.L.Term V) :
    (P.p s x).realize v = P.p s (x.realize v) := rfl
theorem rz (v : V → M) (s : P.S) :
    (P.z s : P.L.Term V).realize v = P.z s := by
  change P.p s (Structure.funMap (L := P.L) (.zero s)
    (fun i => Term.realize v (Fin.elim0 i))) = _
  unfold z
  congr 2
  funext i
  exact Fin.elim0 i
theorem rn (v : V → M) (s : P.S) (x : P.L.Term V) :
    (P.n s x).realize v = P.n s (x.realize v) := rfl
theorem rb (v : V → M) (s : P.S) (x y : P.L.Term V) :
    (P.b s x y).realize v = P.b s (x.realize v) (y.realize v) := by
  change P.p s (Structure.funMap (L := P.L) (.plus s) (fun i => Term.realize v (![x,y] i))) = _
  unfold b
  congr 2
  funext i
  fin_cases i <;> rfl
theorem rt (v : V → M) (f : P.F) (x : Fin (P.r f) → P.L.Term V) :
    (P.t f x).realize v = P.t f (fun i => (x i).realize v) := rfl

theorem ip (s : P.S) (x : Σ s, D s) :
    @p P _ (P.tagged T) s x = ⟨s,P.get s x⟩ := rfl
theorem iz (s : P.S) : @z P _ (P.tagged T) s = ⟨s,0⟩ := by
  change Sigma.mk s (P.get s (Sigma.mk s (0 : D s))) = _
  rw [get_put]
theorem ineg (s : P.S) (x : Σ s, D s) :
    @n P _ (P.tagged T) s x = ⟨s,-P.get s x⟩ := by
  change Sigma.mk s (P.get s (Sigma.mk s (-P.get s x))) = _
  rw [get_put]
theorem ib (s : P.S) (x y : Σ s, D s) :
    @b P _ (P.tagged T) s x y = ⟨s,P.get s x + P.get s y⟩ := by
  change Sigma.mk s (P.get s (Sigma.mk s (P.get s x + P.get s y))) = _
  rw [get_put]
theorem it (f : P.F) (x : Fin (P.r f) → Σ s, D s) :
    @t P _ (P.tagged T) f x = ⟨P.o f,T f (fun i => P.get (P.I f i) (x i))⟩ := by
  change Sigma.mk (P.o f) (P.get (P.o f)
    (Sigma.mk (P.o f) (T f (fun i => P.get (P.I f i) (x i))))) = _
  rw [get_put]

abbrev carrier (A : Type u) [P.L.Structure A] (s : P.S) := ↥(range (P.p s : A → A))

variable (h : @Theory.Model P.L M inferInstance
  (@Language.completeTheory P.L (Σ s, D s) (P.tagged T)))

@[instance_reducible] def group (s : P.S) : AddCommGroup (P.carrier M s) := by
  letI : P.L.Structure (Σ s, D s) := P.tagged T
  letI : M ⊨ P.L.completeTheory (Σ s, D s) := h
  let v : Fin 3 → P.L.Term (Fin 3) := Term.var
  have comm (x y : M) : P.b s x y = P.b s y x := by
    have q := realize_all_transfer (M := M) (A := Σ s, D s)
      ((P.b s (v 0) (v 1)).equal (P.b s (v 1) (v 0))) (fun _ => by
        simp only [Formula.realize_equal,rb,ib,add_comm]) ![x,y,y]
    simp only [Formula.realize_equal,rb,v,Term.realize_var] at q
    exact q
  have assoc (x y w : M) : P.b s (P.b s x y) w = P.b s x (P.b s y w) := by
    have q := realize_all_transfer (M := M) (A := Σ s, D s)
      ((P.b s (P.b s (v 0) (v 1)) (v 2)).equal (P.b s (v 0) (P.b s (v 1) (v 2))))
      (fun _ => by simp only [Formula.realize_equal,rb,ib,get_put,add_assoc]) ![x,y,w]
    simp only [Formula.realize_equal,rb,v,Term.realize_var] at q
    exact q
  have inv (x : M) : P.b s (P.n s x) x = P.z s := by
    have q := realize_all_transfer (M := M) (A := Σ s, D s)
      ((P.b s (P.n s (v 0)) (v 0)).equal (P.z s)) (fun _ => by
        simp only [Formula.realize_equal,rb,rn,rz,ib,ineg,iz,get_put,neg_add_cancel]) ![x,x,x]
    simp only [Formula.realize_equal,rb,rn,rz,v,Term.realize_var] at q
    exact q
  have id (x : P.carrier M s) : P.b s (P.z s) x.val = x.val := by
    obtain ⟨x,a,rfl⟩ := x
    have q := realize_all_transfer (M := M) (A := Σ s, D s)
      ((P.b s (P.z s) (P.p s (v 0))).equal (P.p s (v 0))) (fun _ => by
        simp only [Formula.realize_equal,rb,rz,rp,ib,iz,ip,get_put,zero_add]) ![a,a,a]
    simp only [Formula.realize_equal,rb,rz,rp,v,Term.realize_var] at q
    exact q
  letI : Zero (P.carrier M s) := ⟨⟨P.z s,mem_range_self _⟩⟩
  letI : Neg (P.carrier M s) := ⟨fun x => ⟨P.n s x.val,mem_range_self _⟩⟩
  letI : Add (P.carrier M s) := ⟨fun x y => ⟨P.b s x.val y.val,mem_range_self _⟩⟩
  exact {
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc x y w := Subtype.ext (assoc x.val y.val w.val)
    zero_add x := Subtype.ext (id x)
    add_zero x := Subtype.ext ((comm _ _).trans (id x))
    neg_add_cancel x := Subtype.ext (inv x.val)
    add_comm x y := Subtype.ext (comm _ _)
  }

theorem real_update {k : ℕ} (v : V → M) (x : Fin k → P.L.Term V)
    (i : Fin k) (a : P.L.Term V) :
    (fun j => (update x i a j).realize v) = update (fun j => (x j).realize v) i (a.realize v) :=
  funext (apply_update (fun _ => Term.realize v) x i a)

theorem get_update (f : P.F) (x : Fin (P.r f) → Σ s, D s)
    (i : Fin (P.r f)) (a : Σ s, D s) :
    (fun j => P.get (P.I f j) (update x i a j)) =
    update (fun j => P.get (P.I f j) (x j)) i (P.get (P.I f i) a) :=
  funext (apply_update (fun j => P.get (P.I f j)) x i a)

include h in
theorem add_op (f : P.F) (x : Fin (P.r f) → M) (i : Fin (P.r f)) (a c : M) :
    P.t f (update x i (P.b (P.I f i) a c)) =
    P.b (P.o f) (P.t f (update x i a)) (P.t f (update x i c)) := by
  let : P.L.Structure (Σ s, D s) := P.tagged T
  let : M ⊨ P.L.completeTheory (Σ s, D s) := h
  let W := Fin (P.r f) ⊕ Bool
  let v (j : Fin (P.r f)) : P.L.Term W := .var (.inl j)
  let u (l : Bool) : P.L.Term W := .var (.inr l)
  let w : W → M := Sum.elim x (fun l => if l then c else a)
  have q := realize_all_transfer (M := M) (A := Σ s, D s)
    ((P.t f (update v i (P.b (P.I f i) (u false) (u true)))).equal
      (P.b (P.o f) (P.t f (update v i (u false))) (P.t f (update v i (u true)))))
    (fun _ => by
      simp only [Formula.realize_equal,rt,rb,real_update,it,ib,get_update,get_put,
        MultilinearMap.map_update_add]) w
  simp only [Formula.realize_equal,rt,rb,real_update,v,u,Term.realize_var] at q
  exact q

theorem val_update (f : P.F) (x : ∀ j, P.carrier M (P.I f j)) (i : Fin (P.r f))
    (a : P.carrier M (P.I f i)) :
    (fun j => (update x i a j).val) = update (fun j => (x j).val) i a.val :=
  funext (apply_update (fun j (y : P.carrier M (P.I f j)) => y.val) x i a)

def tensors : @Ops P (P.carrier M) (P.group T h) := by
  let := P.group T h
  intro f
  let g (x : ∀ j, P.carrier M (P.I f j)) : P.carrier M (P.o f) :=
    ⟨P.t f (fun j => (x j).val),mem_range_self _⟩
  have ha (x : ∀ j, P.carrier M (P.I f j)) (i : Fin (P.r f)) (a c : P.carrier M (P.I f i)) :
      g (update x i (a+c)) = g (update x i a) + g (update x i c) := by
    apply Subtype.ext
    change P.t f (fun j => (update x i (a+c) j).val) =
      P.b (P.o f) (P.t f (fun j => (update x i a j).val)) (P.t f (fun j => (update x i c j).val))
    rw [val_update,val_update,val_update]
    exact P.add_op T h f _ i a.val c.val
  refine {toFun := g, map_update_add' := ?_, map_update_smul' := ?_}
  all_goals
    intro inst
    have he : inst = instDecidableEqFin _ := Subsingleton.elim _ _
    subst inst
  · exact ha
  intro x i k a
  let m := AddMonoidHom.mk' (fun z => g (update x i z)) (ha x i)
  exact m.map_zsmul k a

/-- The same complete-theory model receives every small subfamily of D. -/
theorem modelHost [Nonempty P.S] [Countable P.S] [Countable P.F] {κ : Cardinal.{u}}
    (hk : ℵ₀ < κ) (hp : (2 : Cardinal) ^< κ = κ) : CommonHost P κ := by
  intro A _ U
  let s₀ : P.S := Classical.choice inferInstance
  have : Nonempty (Σ s, A s) := ⟨⟨s₀,0⟩⟩
  let : P.L.Structure (Σ s, A s) := P.tagged U
  have hl := P.count hk
  obtain ⟨N,hN,hu⟩ := exists_elementarilyUniversal_model (L := P.L) (Σ s, A s) hk hl hp
  have hn : N ⊨ P.L.completeTheory (Σ s, A s) := inferInstance
  let g := P.group U hn
  let H := P.tensors U hn
  refine ⟨P.carrier N,g,H,fun _ => (mk_subtype_le _).trans hN,?_⟩
  rintro X _ hX V ⟨d,hd,hV⟩
  have : Nonempty (Σ s, X s) := ⟨⟨s₀,0⟩⟩
  let i : (Σ s, X s) → Σ s, A s := fun x => ⟨x.1,d x.1 x.2⟩
  have hi : Injective i := by
    rintro ⟨s,x⟩ ⟨s',y⟩ he
    have hs : s = s' := congrArg Sigma.fst he
    subst s'
    exact congrArg (Sigma.mk s) (hd s (sigma_mk_injective he))
  have hv := InvariantsUniversality.FamilyLeftCompletion.cardinal_sigma_bound X hk.le
    (mk_le_aleph0.trans hk.le) hX
  obtain ⟨e,he,hm⟩ := smallPartial (L := P.L) (N := N) hk.le hl.le hu i hi hv
  have fixed (s : P.S) (x : X s) : P.p s (e ⟨s,x⟩) = e ⟨s,x⟩ := by
    apply hm (.tag s) (fun _ => ⟨s,x⟩) ⟨s,x⟩
    change Sigma.mk s (P.get s (Sigma.mk s (d s x))) = Sigma.mk s (d s x)
    rw [get_put]
  let l (s : P.S) (x : X s) : P.carrier N s := ⟨e ⟨s,x⟩,_,fixed s x⟩
  have hadd (s : P.S) (x y : X s) : l s (x+y) = l s x + l s y := by
    have hxy := hm (.plus s) ![⟨s,x⟩,⟨s,y⟩] ⟨s,x+y⟩ (by
      change Sigma.mk s (P.get s (Sigma.mk s (d s x)) + P.get s (Sigma.mk s (d s y))) =
        Sigma.mk s (d s (x+y))
      rw [get_put,get_put,map_add])
    have hv' : e ∘ ![⟨s,x⟩,⟨s,y⟩] = ![e ⟨s,x⟩,e ⟨s,y⟩] := by funext j; fin_cases j <;> rfl
    rw [hv'] at hxy
    apply Subtype.ext
    change e ⟨s,x+y⟩ = P.b s (e ⟨s,x⟩) (e ⟨s,y⟩)
    rw [b,hxy,fixed]
  let E (s : P.S) := (AddMonoidHom.mk' (l s) (hadd s)).toIntLinearMap
  refine ⟨E,fun s _ _ h₀ => sigma_mk_injective (he (congrArg Subtype.val h₀)),?_⟩
  intro f x
  let a (j : Fin (P.r f)) : Σ s, X s := ⟨P.I f j,x j⟩
  have hfx := hm (.op f) a ⟨P.o f,V f x⟩ (by
    change Sigma.mk (P.o f)
      (U f (fun j => P.get (P.I f j) (Sigma.mk (P.I f j) (d (P.I f j) (x j))))) =
      Sigma.mk (P.o f) (d (P.o f) (V f x))
    simp only [get_put,hV])
  apply Subtype.ext
  change P.t f (e ∘ a) = e ⟨P.o f,V f x⟩
  rw [t,hfx,fixed]

#print axioms modelHost
end
end IU.More.Sig
end

section
open Cardinal Function MultilinearMap
namespace IU.More
universe u

/-- The free-input direction of Wᵣ ≤ Tᵣ, for a single actual tensor host. -/
theorem weak_of_tensor {a b : Cardinal.{u}} (ha : ℵ₀ ≤ a) {r : ℕ}
    (X : Fin r → Type u) (Y : Type u) [∀ i, AddCommGroup (X i)] [AddCommGroup Y]
    (H : MultilinearMap ℤ X Y) (hx : ∀ i, #(X i) ≤ b) (hy : #Y ≤ b)
    (hu : ∀ (A : Fin r → Type u) (C : Type u) [∀ i, AddCommGroup (A i)] [AddCommGroup C],
      (∀ i, #(A i) ≤ a) → #C ≤ a → ∀ T : MultilinearMap ℤ A C,
      ∃ (e : ∀ i, A i →ₗ[ℤ] X i) (g : C →ₗ[ℤ] Y), (∀ i, Injective (e i)) ∧
        Injective g ∧ ∀ x, H (fun i => e i (x i)) = g (T x)) :
    ∃ W : (Fin r → b.ord.ToType) → b.ord.ToType, ∀ D : (Fin r → a.ord.ToType) → a.ord.ToType,
      ∃ (f : Fin r → a.ord.ToType → b.ord.ToType) (g : a.ord.ToType ↪ b.ord.ToType),
        ∀ x, W (fun i => f i (x i)) = g (D x) := by
  classical
  let p (i : Fin r) : X i ↪ b.ord.ToType :=
    ((le_def _ _).mp ((hx i).trans_eq (mk_ord_toType b).symm)).some
  obtain ⟨q⟩ := (le_def Y b.ord.ToType).mp (hy.trans_eq (mk_ord_toType b).symm)
  refine ⟨fun z => q (H (fun i => invFun (p i) (z i))), fun D => ?_⟩
  let S := a.ord.ToType
  let F := Π₀ _ : S, ℤ
  have : Infinite S := aleph0_le_mk_iff.mp (ha.trans_eq (mk_ord_toType a).symm)
  have hF : #F ≤ a := by
    rw [← mk_congr (finsuppEquivDFinsupp : (S →₀ ℤ) ≃ F), mk_finsupp_lift_of_infinite,
      lift_uzero, mk_int, lift_aleph0, max_eq_left (aleph0_le_mk S)]
    exact (mk_ord_toType a).le
  let u : S ↪ F := ⟨fun j => DFinsupp.single j 1,DFinsupp.single_left_injective
    (β := fun _ : S => ℤ) (b := fun _ => 1) (fun _ => one_ne_zero)⟩
  let L := fun z => MultilinearMap.mkPiRing ℤ (Fin r) (u (D z))
  let T := fromDFinsuppEquiv (fun _ : Fin r => S) ℤ (M := fun _ _ => ℤ) L
  obtain ⟨e,g,_,hg,he⟩ := hu (fun _ => F) F (fun _ => hF) hF T
  refine ⟨fun i j => p i (e i (u j)),u.trans ((⟨g,hg⟩ : F ↪ Y).trans q),fun x => ?_⟩
  have hT : T (fun i => u (x i)) = u (D x) := by
    simpa only [L,mkPiRing_apply,Finset.prod_const_one,one_smul] using!
      fromDFinsuppEquiv_single (R := ℤ) (N := F) (M := fun _ _ => ℤ) (κ := fun _ : Fin r => S) L x (fun _ => 1)
  have hp (i : Fin r) (z : X i) : invFun (p i) (p i z) = z := leftInverse_invFun (p i).injective z
  simp only [hp]
  exact congrArg q ((he _).trans (congrArg g hT))

#print axioms weak_of_tensor
end IU.More
end

section
namespace IU.More
open Cardinal Function
universe u

def singleSig (r : ℕ) (hr : 0 < r) : Sig.{u} :=
  ⟨ULift.{u} (Fin r) ⊕ PUnit.{u+1}, PUnit.{u+1}, fun _ => r, fun _ => hr,
    fun _ i => (.inl ⟨i⟩), fun _ => (.inr PUnit.unit)⟩

instance (r : ℕ) (hr : 0 < r) : Countable (singleSig.{u} r hr).S :=
  inferInstanceAs (Countable (ULift.{u} (Fin r) ⊕ PUnit.{u+1}))
instance (r : ℕ) (hr : 0 < r) : Countable (singleSig.{u} r hr).F :=
  inferInstanceAs (Countable (PUnit.{u+1}))
instance (r : ℕ) (hr : 0 < r) : Nonempty (singleSig.{u} r hr).S := ⟨(.inr PUnit.unit)⟩

def singleTensorHost (r : ℕ) (a κ : Cardinal.{u}) : Prop :=
  ∃ (X : Fin r → Type u) (Y : Type u) (_ : ∀ i, AddCommGroup (X i)) (_ : AddCommGroup Y)
    (H : MultilinearMap ℤ X Y), (∀ i, #(X i) ≤ κ) ∧ #Y ≤ κ ∧
    ∀ (A : Fin r → Type u) (C : Type u) [∀ i, AddCommGroup (A i)] [AddCommGroup C],
      (∀ i, #(A i) ≤ a) → #C ≤ a → ∀ T : MultilinearMap ℤ A C,
      ∃ (e : ∀ i, A i →ₗ[ℤ] X i) (g : C →ₗ[ℤ] Y), (∀ i, Injective (e i)) ∧
        Injective g ∧ ∀ x, H (fun i => e i (x i)) = g (T x)

def weakHost (r : ℕ) (a κ : Cardinal.{u}) : Prop :=
  ∃ W : (Fin r → κ.ord.ToType) → κ.ord.ToType, ∀ D : (Fin r → a.ord.ToType) → a.ord.ToType,
    ∃ (f : Fin r → a.ord.ToType → κ.ord.ToType) (g : a.ord.ToType ↪ κ.ord.ToType),
      ∀ x, W (fun i => f i (x i)) = g (D x)

/-- WeakArrayNumber with Array, Slot, WeakArrayReceives and CofinalAt unfolded. -/
noncomputable def weakNumber (r : ℕ) (a κ : Cardinal.{u}) : Cardinal.{u} :=
  sInf {q | ∃ S : Set ((Fin r → κ.ord.ToType) → κ.ord.ToType), #S ≤ q ∧
    ∀ D : (Fin r → a.ord.ToType) → a.ord.ToType, ∃ W ∈ S,
      ∃ (f : Fin r → a.ord.ToType → κ.ord.ToType) (g : a.ord.ToType ↪ κ.ord.ToType),
        ∀ x, W (fun i => f i (x i)) = g (D x)}

theorem weakNumber_one {r : ℕ} {a κ : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (hw : weakHost r a κ) : weakNumber r a κ = 1 := by
  obtain ⟨W,h⟩ := hw
  have ha' : Nonempty a.ord.ToType :=
    mk_ne_zero_iff.mp ((aleph0_pos.trans_le ha).trans_eq (mk_ord_toType a).symm).ne'
  unfold weakNumber
  apply le_antisymm
  · apply csInf_le (OrderBot.bddBelow _)
    exact ⟨{W},(mk_singleton W).le, fun D => ⟨W,rfl,h D⟩⟩
  · apply le_csInf
    · exact ⟨1,{W},(mk_singleton W).le, fun D => ⟨W,rfl,h D⟩⟩
    · rintro q ⟨S,hS,hc⟩
      obtain ⟨U,hU,_⟩ := hc (fun _ => Classical.choice ha')
      exact ((Cardinal.one_le_iff_ne_zero.trans mk_ne_zero_iff).mpr (show Nonempty S from ⟨⟨U,hU⟩⟩)).trans hS

#print axioms weakNumber_one

theorem single_and_weak {a κ : Cardinal.{u}} (ha : ℵ₀ ≤ a)
    (r : ℕ) (hr : 0 < r) (h : FamilyHost (singleSig r hr) a κ) :
    singleTensorHost r a κ ∧ weakHost r a κ := by
  obtain ⟨Y,yg,U,hY,hU⟩ := h
  have ht : singleTensorHost r a κ := by
    refine ⟨fun i => Y (.inl ⟨i⟩), Y (.inr PUnit.unit), fun i => yg (.inl ⟨i⟩), yg (.inr PUnit.unit),
      U PUnit.unit, fun _ => hY _, hY _, ?_⟩
    intro A C ag cg hA hC T
    let D : (singleSig.{u} r hr).S → Type u := Sum.elim (fun i => A i.down) (fun _ => C)
    let _ : ∀ s, AddCommGroup (D s) := fun
      | (.inr PUnit.unit) => cg
      | (.inl ⟨i⟩) => ag i
    have hD : ∀ s, #(D s) ≤ a := fun
      | (.inr PUnit.unit) => hC
      | (.inl ⟨i⟩) => hA i
    obtain ⟨e,he,heT⟩ := hU D hD (fun _ => T)
    exact ⟨fun i => e (.inl ⟨i⟩),e (.inr PUnit.unit),fun _ => he _,he _,heT PUnit.unit⟩
  refine ⟨ht,?_⟩
  obtain ⟨X,Z,xg,zg,H,hX,hZ,hH⟩ := ht
  exact @weak_of_tensor a κ ha r X Z xg zg H hX hZ hH

#print axioms single_and_weak
end IU.More
end

section
open Function Cardinal InvariantsUniversality.LeftCompletion
  InvariantsUniversality.FamilyLeftCompletion InvariantsUniversality.ModelHistory
open scoped Cardinal commutatorElement

namespace IU.More
universe u

def receivesGroups (P : ∀ G : Type u, Group G → Prop) (a : Cardinal.{u})
    (H : Type u) [Group H] : Prop :=
  ∀ (G : Type u) [g : Group G], #G ≤ a → P G g → ∃ f : G →* H, Injective f

def groupHosts (P : ∀ G : Type u, Group G → Prop) (a κ : Cardinal.{u}) : Prop :=
  (∃ (H : Type u) (g : Group H), #H ≤ κ ∧ P H g ∧ @receivesGroups P a H g) ∧
  (∃ (H : Type u) (g : Group H), #H ≤ κ ∧ @receivesGroups P a H g)

private structure Code (W : Type u) (T : Set GroupIdentity) where
  carrier : Set W
  group : Group carrier
  lawful : @SatisfiesGroupIdentities carrier group T

/-- A restricted sum with no ball predicates. Transfer the group itself, before completion. -/
theorem groupHosts_of_words {a κ : Cardinal.{u}} (ha : a ≤ κ) (hk : ℵ₀ < κ)
    (hp : (2 : Cardinal) ^< κ = κ) (P : ∀ G : Type u, Group G → Prop)
    (T : Set GroupIdentity) (hP : ∀ (X : Type u) [g : Group X], P X g ↔ SatisfiesGroupIdentities X T) :
    groupHosts P a κ := by
  classical
  let W := a.ord.ToType
  let J := Code W T
  let G (j : J) : Type u := j.carrier
  let _ (j : J) : Group (G j) := j.group
  have hW : #W = a := Cardinal.mk_ord_toType a
  have hG (j : J) : #(G j) ≤ κ := (Cardinal.mk_subtype_le _).trans (hW.trans_le ha)
  let proj (j : J) : restrictedGroup G →* G j :=
    (Pi.evalMonoidHom G j).comp (restrictedGroup G).subtype
  have hT : SatisfiesGroupIdentities (restrictedGroup G) T :=
    groupIdentities_of_injective_family proj (fun _ _ h => Subtype.ext h) (fun j => j.lawful)
  let e (j : J) : G j →* restrictedGroup G := restrictedGuest j
  have he (j : J) : Injective (e j) := by
    intro x y h
    simpa only [e, restrictedGuest_at] using congrArg (fun z : restrictedGroup G => z.val j) h
  let B : RationalBallSystem (restrictedGroup G) PEmpty.{u+1} :=
    ⟨fun _ _ _ => False, PEmpty.elim, PEmpty.elim, PEmpty.elim, PEmpty.elim⟩
  obtain ⟨H,g,_,hH,hL,f,hf,_⟩ := exists_transferredBalls_identities B T hT e he
    (fun _ _ i => PEmpty.elim i) hk hp (Cardinal.mk_le_aleph0.trans_lt hk) hG
  let _ := g
  have h : receivesGroups P a H := by
    intro X _ hX hx
    let i : X ↪ W := Classical.choice ((Cardinal.le_def _ _).mp (hX.trans_eq hW.symm))
    let d := (Equiv.ofInjective i i.injective).symm
    let _ : Group (Set.range i) := d.group
    let m : Set.range i ≃* X := d.mulEquiv
    let j : J := ⟨Set.range i, inferInstance,
      groupIdentities_of_injective m.toMonoidHom m.injective ((hP X).mp hx)⟩
    exact ⟨(f j).comp m.symm.toMonoidHom, (hf j).comp m.symm.injective⟩
  exact ⟨⟨H,g,hH,(hP H).mpr hL,h⟩, ⟨H,g,hH,h⟩⟩

def classTwo (G : Type u) (g : Group G) : Prop :=
  letI := g
  ∀ x y z : G, Commute x ⁅y,z⁆

def boundedExponent (e : ℕ) (G : Type u) (g : Group G) : Prop :=
  letI := g
  classTwo G g ∧ ∀ x : G, x ^ e = 1

def boundedDerived (n : ℕ) (G : Type u) (g : Group G) : Prop :=
  letI := g
  classTwo G g ∧ ∀ x : commutator G, x ^ n = 1

private def wpow (w : GroupWord (Fin 3)) : ℕ → GroupWord (Fin 3)
  | 0 => .one
  | n+1 => .mul (wpow w n) w

private theorem eval_wpow {G : Type u} [Group G] (v : Fin 3 → G) (w : GroupWord (Fin 3))
    (n : ℕ) : (wpow w n).eval v = w.eval v ^ n := by
  induction n with
  | zero => exact (pow_zero _).symm
  | succ n ih => rw [wpow, GroupWord.eval, ih, pow_succ]

/-- Zero gives the vacuous power law. -/
private def laws (e n : ℕ) : Set GroupIdentity :=
  let x : GroupWord (Fin 3) := .letter 0
  let c : GroupWord (Fin 3) :=
    .mul (.mul (.mul (.letter 1) (.letter 2)) (.inv (.letter 1))) (.inv (.letter 2))
  {⟨3,.mul x c,.mul c x⟩, ⟨3,wpow x e,.one⟩, ⟨3,wpow c n,.one⟩}

private theorem laws_iff (e n : ℕ) (G : Type u) [g : Group G] :
    SatisfiesGroupIdentities G (laws e n) ↔
      classTwo G g ∧ (∀ x : G, x ^ e = 1) ∧ ∀ d : commutator G, d ^ n = 1 := by
  simp only [SatisfiesGroupIdentities, laws, Set.forall_mem_insert, Set.forall_mem_singleton,
    eval_wpow, GroupWord.eval]
  constructor
  · rintro ⟨hc,he,hn⟩
    have h : classTwo G g := fun x y z => hc ![x,y,z]
    refine ⟨h, fun x => he ![x,x,x], fun d => Subtype.ext ?_⟩
    have hz : Subgroup.closure (commutatorSet G) ≤ Subgroup.center G := by
      rw [← commutator_eq_closure]
      exact Subgroup.commutator_le.mpr fun x _ y _ =>
        Subgroup.mem_center_iff.mpr fun z => (h z x y).eq
    refine Subgroup.closure_induction (p := fun x _ => x ^ n = 1)
      ?_ (one_pow _) ?_ ?_ (show d.val ∈ Subgroup.closure (commutatorSet G) by
        rw [← commutator_eq_closure]; exact d.property)
    · rintro _ ⟨x,y,rfl⟩
      exact hn ![1,x,y]
    · intro x y _ hy hx hy'
      have hxy : Commute x y := Subgroup.mem_center_iff.mp (hz hy) x
      rw [hxy.mul_pow,hx,hy',one_mul]
    · intro x _ hx
      rw [inv_pow,hx,inv_one]
  · rintro ⟨hc,he,hn⟩
    refine ⟨fun v => (hc (v 0) (v 1) (v 2)).eq, fun v => he (v 0), fun v => ?_⟩
    exact congrArg Subtype.val (hn ⟨⁅v 1,v 2⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩)

/-- The internal and external group cases of uni:more. -/
theorem moreGroups {a κ : Cardinal.{u}} (ha : a ≤ κ) (hk : ℵ₀ < κ)
    (hp : (2 : Cardinal) ^< κ = κ) :
    groupHosts classTwo a κ ∧
    (∀ e : ℕ, 3 ≤ e → groupHosts (boundedExponent e) a κ) ∧
    (∀ n : ℕ, 2 ≤ n → groupHosts (boundedDerived n) a κ) := by
  refine ⟨groupHosts_of_words ha hk hp _ (laws 0 0) ?_,
    fun e _ => groupHosts_of_words ha hk hp _ (laws e 0) ?_,
    fun n _ => groupHosts_of_words ha hk hp _ (laws 0 n) ?_⟩
  all_goals intro X g; simp [laws_iff, boundedExponent, boundedDerived]

#print axioms groupHosts_of_words
#print axioms moreGroups
end IU.More
end

section
namespace IU.More
open Cardinal
open scoped Ordinal
universe u

theorem cardinal_input {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hs : IsStrongLimit κ)
    (hc : κ.ord.cof = ℵ₀) : κ < κ ^ ℵ₀ ∧ (2 : Cardinal) ^< κ = κ := by
  refine ⟨hc ▸ lt_power_cof_ord hκ.le, le_antisymm
    (powerlt_le.mpr fun _ ht => (hs.isStrongPrelimit ht).le) ?_⟩
  exact le_of_not_gt fun ht => (cantor _).not_ge (le_powerlt _ ht)

theorem beth_input : ℵ₀ < beth.{u} ω ∧ IsStrongLimit (beth.{u} ω) ∧
    (beth.{u} ω).ord.cof = ℵ₀ := by
  refine ⟨beth_zero ▸ beth_strictMono Ordinal.omega0_pos,
    isStrongLimit_beth.mpr Ordinal.isSuccLimit_omega0.isSuccPrelimit, ?_⟩
  exact (Ordinal.cof_map_of_isNormal (isNormal_ord.comp isNormal_beth)
    Ordinal.isSuccLimit_omega0).trans Ordinal.cof_omega0

#print axioms cardinal_input
#print axioms beth_input
end IU.More
end

namespace IU.More
open Cardinal
open scoped Ordinal
universe u

def Sig.Largest (P : Sig.{u}) (r : ℕ) : Prop :=
  (∀ f, P.r f ≤ r) ∧ ∃ f, P.r f = r

def Sig.Separated (P : Sig.{u}) : Prop :=
  ∀ (f g : P.F) (i : Fin (P.r g)), P.o f ≠ P.I g i

/-- One host for each fixed class in uni:main. In the second clause
the attained maximum gives nonemptiness. Countable includes finite. -/
def Hosts (a κ : Cardinal.{u}) : Prop :=
  (∀ r : ℕ, 0 < r → singleTensorHost r a κ ∧ weakHost r a κ ∧ weakNumber r a κ = 1) ∧
  (∀ (P : Sig.{u}) [Countable P.S] [Countable P.F] (r : ℕ),
    P.Largest r → P.Separated → FamilyHost P a κ) ∧
  groupHosts classTwo a κ ∧
  (∀ e : ℕ, 3 ≤ e → groupHosts (boundedExponent e) a κ) ∧
  (∀ n : ℕ, 2 ≤ n → groupHosts (boundedDerived n) a κ)

/-- Boundary-of-Universality, uni:more, with λ = a. -/
theorem uni_more {a κ : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hak : a ≤ κ) (hk : ℵ₀ < κ)
    (hp : (2 : Cardinal) ^< κ = κ) : Hosts a κ := by
  have single (r : ℕ) (hr : 0 < r) := single_and_weak ha r hr
    (moreFamilies _ hak ((singleSig r hr).modelHost hk hp))
  refine ⟨fun r hr => ⟨(single r hr).1,(single r hr).2,weakNumber_one ha (single r hr).2⟩,
    ?_, moreGroups hak hk hp⟩
  intro P _ _ _ hr _
  obtain ⟨f,_⟩ := hr.2
  have : Nonempty P.S := ⟨P.o f⟩
  exact moreFamilies P hak (P.modelHost hk hp)

theorem uni_more_singular {a κ : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hak : a ≤ κ)
    (hs : IsStrongLimit κ) (hc : κ.ord.cof = ℵ₀) (hsing : κ.ord.cof < κ) :
    (2 : Cardinal) ^< κ = κ ∧ κ < κ ^ ℵ₀ ∧ Hosts a κ := by
  have hk : ℵ₀ < κ := hc ▸ hsing
  obtain ⟨ht,hp⟩ := cardinal_input hk hs hc
  exact ⟨hp,ht,uni_more ha hak hk hp⟩

theorem uni_more_beth {a : Cardinal.{u}} (ha : ℵ₀ ≤ a) (hab : a ≤ beth ω) :
    (2 : Cardinal) ^< beth.{u} ω = beth ω ∧ beth.{u} ω < beth.{u} ω ^ ℵ₀ ∧ Hosts a (beth ω) := by
  obtain ⟨hk,hs,hc⟩ := beth_input.{u}
  exact uni_more_singular ha hab hs hc (hc.trans_lt hk)

#print axioms uni_more
#print axioms uni_more_singular
#print axioms uni_more_beth
end IU.More
