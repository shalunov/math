module
public import StrictNewtonUnits16
public import Lifting
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Classical
namespace EAC.ResultI.Toric16.Kummer
open Branch
variable {d:ℕ}

abbrev LogDomain (d:ℕ):=Fin d→↥(H 1)
def halfSet (d:ℕ):Set (Vec d):=Set.pi univ (fun _=>H 1)
def halfHomeo : LogDomain d ≃ₜ ↥(halfSet d) where
  toFun v:=⟨fun i=>(v i).val,fun i _=>(v i).2⟩
  invFun u:=fun i=>⟨u.val i,u.2 i (Set.mem_univ i)⟩
  left_inv _:=rfl
  right_inv _:=rfl
  continuous_toFun:=(continuous_pi fun i=>continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
  continuous_invFun:=continuous_pi fun i=>((continuous_apply i).comp continuous_subtype_val).subtype_mk _
instance : ContractibleSpace (LogDomain d) := by
  have cv:Convex ℝ (halfSet d):=convex_pi (fun _ _=>convex_H zero_lt_one)
  have ne:(halfSet d).Nonempty:=⟨fun _=>(H_nonempty zero_lt_one).choose,fun _ _=>(H_nonempty zero_lt_one).choose_spec⟩
  letI:=cv.contractibleSpace ne
  exact halfHomeo.contractibleSpace
instance : LocallyPathConnectedSpace (LogDomain d) := by
  have op:IsOpen (halfSet d):=isOpen_set_pi (Set.finite_univ) (fun _ _=>open_H 1)
  letI:=op.locallyPathConnectedSpace
  exact halfHomeo.symm.locallyPathConnectedSpace

def punctured (d:ℕ):Set (Vec d):={x|∀i,x i∈disk 1}
def sheetExp : C(LogDomain d,Vec d) := ⟨fun v i=>exp (v i).val,
  continuous_pi fun i=>continuous_exp.comp (continuous_subtype_val.comp (continuous_apply i))⟩
theorem sheetExp_punctured (v:LogDomain d):sheetExp v∈punctured d:=
  fun i=>⟨(v i).2,exp_ne_zero _⟩
def translate (k:Fin d→ℤ) : C(LogDomain d,LogDomain d) := ⟨fun v i=>
  ⟨(v i).val+k i*τ,(Branch.shift_mem _ _).mpr (v i).2⟩,
  continuous_pi fun i=>((continuous_subtype_val.comp (continuous_apply i)).add continuous_const).subtype_mk _⟩
theorem translate_exp (k:Fin d→ℤ) (v:LogDomain d):sheetExp (translate k v)=sheetExp v:=
  funext fun i=>exp_periodic.int_mul (k i) (v i).val

variable {E:Type*} [TopologicalSpace E] (p:E→Vec d)
def Sheet := {L:C(LogDomain d,E) // p ∘ L=sheetExp}
def perm (k:Fin d→ℤ) : Equiv.Perm (Sheet p) where
  toFun L:=⟨L.val.comp (translate k),funext fun v=>(congrFun L.2 (translate k v)).trans (translate_exp k v)⟩
  invFun L:=⟨L.val.comp (translate (-k)),funext fun v=>(congrFun L.2 (translate (-k) v)).trans (translate_exp (-k) v)⟩
  left_inv L:=by
    apply Subtype.ext;apply ContinuousMap.ext;intro v
    change L.val (translate k (translate (-k) v))=L.val v;congr 1
    funext i;apply Subtype.ext;change (v i).1+((-k i:ℤ):ℂ)*τ+(k i:ℂ)*τ=(v i).1;push_cast;ring
  right_inv L:=by
    apply Subtype.ext;apply ContinuousMap.ext;intro v
    change L.val (translate (-k) (translate k v))=L.val v;congr 1
    funext i;apply Subtype.ext;change (v i).1+(k i:ℂ)*τ+((-k i:ℤ):ℂ)*τ=(v i).1;push_cast;ring

theorem perm_iterate (m:ℕ) (k:Fin d→ℤ) (L:Sheet p) (v:LogDomain d) :
    ((perm p k ^m) L).val v=L.val (translate (m • k) v) := by
  induction m generalizing L v with
  | zero=>change L.val v=L.val (translate (0 • k) v);congr 1;funext i;apply Subtype.ext;simp [translate]
  | succ m ih=>
    rw [pow_succ];change ((perm p k ^m) (perm p k L)).val v=_
    rw [ih];change L.val (translate k (translate (m • k) v))=_
    congr 1;funext i;apply Subtype.ext
    change (v i).val+((m • k i:ℤ):ℂ)*τ+(k i:ℂ)*τ=(v i).val+(((m+1) • k i:ℤ):ℂ)*τ
    simp only [succ_nsmul,Int.cast_add];ring

theorem sheets_finite (cov:IsCoveringMapOn p (punctured d)) (v:LogDomain d)
    (fin:(p ⁻¹' {sheetExp v}).Finite) : Finite (Sheet p) := by
  letI : Finite (p ⁻¹' {sheetExp v}) := fin.to_subtype
  let f (L:Sheet p):↥(p ⁻¹' {sheetExp v}):=⟨L.val v,congrFun L.property v⟩
  apply Finite.of_injective f;intro L G eq
  have h:L.val v=G.val v:=congrArg Subtype.val eq
  apply Subtype.ext
  have uq:=cov.existsUnique_continuousMap_lifts sheetExp (congrFun L.property v) sheetExp_punctured
  exact uq.unique ⟨rfl,L.property⟩ ⟨h.symm,G.property⟩

/-- One positive integer kills ALL deck translations on every sheet of a
finite cover, simultaneously in every logarithmic coordinate. -/
theorem kill_deck (cov:IsCoveringMapOn p (punctured d)) (v:LogDomain d)
    (fin:(p ⁻¹' {sheetExp v}).Finite) :
    ∃m:ℕ,0<m ∧ ∀(L:Sheet p) (k:Fin d→ℤ) (u:LogDomain d),L.val (translate (m • k) u)=L.val u := by
  letI:=sheets_finite p cov v fin
  let m:=Nat.card (Equiv.Perm (Sheet p))
  refine ⟨m,Nat.card_pos,?_⟩;intro L k u
  rw [←perm_iterate,show perm p k ^m=1 from pow_card_eq_one'];rfl

end EAC.ResultI.Toric16.Kummer
end
