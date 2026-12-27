import Law872

/-! Interpret both expressions in (8.8), including the whole restriction
b|J₀, and the quantifier over every realizing map. -/
namespace IU872.ZF.Ops
universe u
variable {V : Type u} (M : Ops V)
def Diff (J L K : V) := ∀ j, M.E j K ↔ M.E j J ∧ ¬ M.E j L
def Restriction (b L c : V) := ∀ j x, M.App c j x ↔ M.E j L ∧ M.App b j x

namespace Model
variable {M} (h : M.Model) {I J K L S U X Y g W D q a b : V}

include h in
theorem restrict_list (hb : M.IsFun b J X) (hl : M.Sub L J) :
    ∃ c, M.IsFun c L X ∧ M.Restriction b L c ∧
      ∀ d, M.IsFun d L X → M.Restriction b L d → d = c := by
  obtain ⟨c,hc,ec⟩ := h.function L X (M.App b) (by zf_form)
    (fun j hj => by
      obtain ⟨x,hx,bx,u⟩ := hb.2 j (hl _ hj)
      exact ⟨x,hx,bx,fun z _ => u z⟩)
  have r : M.Restriction b L c := fun j x => (ec j x).trans
    ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,(h.app_mem hb t.2).2,t.2⟩⟩
  exact ⟨c,hc,r,fun d hd e => h.fun_ext hd hc fun j _ x a' =>
    (r _ _).mpr ((e j x).mp a')⟩

include h in
theorem injection_iff {e : V} {f : M.El K → M.El I} (r : M.MapRep K I f e) :
    M.Injects e K I ↔ ∀ i j, f i = f j → i = j := by
  constructor
  · intro he i j t
    have a := r.2 i
    rw [t] at a
    exact Subtype.ext (he.2 _ _ _ a (r.2 j))
  · refine fun hi => ⟨r.1,fun i j n ei ej => ?_⟩
    let x : M.El K := ⟨i,(h.app_mem r.1 ei).1⟩
    let y : M.El K := ⟨j,(h.app_mem r.1 ej).1⟩
    let z : M.El I := ⟨n,(h.app_mem r.1 ei).2⟩
    exact congrArg Subtype.val (hi x y (((r.iff_app x z).mp ei).symm.trans
      ((r.iff_app y z).mp ej)))

def Bound (a b e : V) :=
  ∀ j i x y, M.App e j i → M.App a i x → M.App b j y → h.TuringLe x y

theorem bound_iff {e : V} {f : M.El K → M.El I} (ha : M.IsFun a I h.tape)
    (hb : M.IsFun b J h.tape) (hk : M.Diff J L K) (r : M.MapRep K I f e) :
    h.Bound a b e ↔ ∀ j : M.El K, h.TuringLe (ha.eval (f j)).val
      (hb.eval ⟨j.val,((hk _).mp j.property).1⟩).val := by
  constructor
  · exact fun u j => u _ _ _ _ (r.2 j) (ha.rep.2 (f j))
      (hb.rep.2 ⟨j.val,((hk _).mp j.property).1⟩)
  · intro u j i x y e' ax by'
    let t : M.El K := ⟨j,(h.app_mem r.1 e').1⟩
    have z := u t
    have ee : (f t).val = i := h.app_unique r.1 (r.2 t) e'
    have av := ha.rep.2 (f t)
    rw [ee] at av
    rw [← h.app_unique ha av ax,← h.app_unique hb
      (hb.rep.2 ⟨t.val,((hk _).mp t.property).1⟩) by']
    exact z

def Sample (D q I a W : V) :=
  ∃ g, M.IsFun g (h.space I h.tape) (h.space I D) ∧
    (∀ z d, M.App g z d ↔ M.IsFun z I h.tape ∧ M.IsFun d I D ∧ M.Draws I q a z d) ∧
    M.LawCode I (h.space I h.tape) g (h.space I D) W

theorem sample_unique {T : V} (u : h.Sample D q I a W) (v : h.Sample D q I a T) : W = T := by
  obtain ⟨g,fg,ag,lg⟩ := u
  obtain ⟨f,ff,af,lf⟩ := v
  obtain rfl := h.fun_ext fg ff (fun z _ d e => (af _ _).mpr ((ag z d).mp e))
  exact h.ext fun z => (lg z).trans (lf z).symm

def ObjectRight (S U D q I a J b : V) :=
  ∃ L K e c W, M.Sub L J ∧ M.Diff J L K ∧ M.Injects e K I ∧ h.Bound a b e ∧
    M.IsFun c L h.tape ∧ M.Restriction b L c ∧ h.Sample D q L c W ∧
    M.RK S (h.space L D) U W

namespace ArrayData
variable {h} (A : h.ArrayData D q I a) (B : h.ArrayData D q J b)

theorem sample : h.Sample D q I a A.law := ⟨A.draw,A.draws,A.draw_iff,A.full⟩

def CodeRight (S U : V) :=
  ∃ L K, M.Sub L J ∧ ∃ hk : M.Diff J L K,
    ∃ f : M.El K → M.El I, M.MapInternal K I f ∧ (∀ i j, f i = f j → i = j) ∧
      (∀ j : M.El K, h.TuringLe (A.param.eval (f j)).val
        (B.param.eval ⟨j.val,((hk _).mp j.property).1⟩).val) ∧
      ∃ c, M.Restriction b L c ∧ ∃ C : h.ArrayData D q L c, C.Below S U

include B in
theorem restriction_data (ad : h.AD) (hq : M.Cover q h.tape D) (hl : M.Sub L J) :
    ∃ K c, M.Diff J L K ∧ M.Restriction b L c ∧ Nonempty (h.ArrayData D q L c) := by
  obtain ⟨K,ek⟩ := h.sep J (fun j => ¬ M.E j L) (by zf_form)
  obtain ⟨c,hc,ec,_⟩ := h.restrict_list B.param hl
  exact ⟨K,c,ek,ec,h.array_data ad hq (fun i hi => B.subset i (hl i hi)) hc⟩

theorem right_iff (ad : h.AD) (hq : M.Cover q h.tape D) :
    h.ObjectRight S U D q I a J b ↔ A.CodeRight B S U := by
  constructor
  · rintro ⟨L,K,e,c,W,hl,hk,he,bd,hc,r,sw,rk⟩
    obtain ⟨C⟩ := h.array_data ad hq (fun i hi => B.subset i (hl i hi)) hc
    obtain rfl := h.sample_unique sw C.sample
    exact ⟨L,K,hl,hk,he.1.eval,⟨e,he.1.rep⟩,(h.injection_iff he.1.rep).mp he,
      (h.bound_iff A.param B.param hk he.1.rep).mp bd,c,r,C,C.below_iff.mp rk⟩
  · rintro ⟨L,K,hl,hk,f,⟨e,ef⟩,inj,bd,c,r,C,be⟩
    exact ⟨L,K,e,c,C.law,hl,hk,(h.injection_iff ef).mpr inj,
      (h.bound_iff A.param B.param hk ef).mpr bd,C.param,r,C.sample,C.below_iff.mpr be⟩

end ArrayData

structure Degrees (D q L : V) : Prop where
  cover : M.Cover q h.tape D
  typed : M.Sub L (h.prod D D)
  classes : ∀ x d, M.App q x d ↔ M.E x h.tape ∧
    ∀ y, M.E y d ↔ M.E y h.tape ∧ h.SameDegree x y
  kernel : ∀ x y d e, M.App q x d → M.App q y e → (d = e ↔ h.SameDegree x y)
  order : ∀ x y d e, M.App q x d → M.App q y e → (M.App L d e ↔ h.TuringLe x y)

theorem degree_objects : ∃ D q L, h.Degrees D q L := by
  obtain ⟨D,q,L,c,t,p,k,o⟩ := h.turing_order
  exact ⟨D,q,L,c,t,p,k,o⟩

/-- Every quantifier outside the support predicate. The two sides of
the printed equivalence are transported separately. -/
def Transfer (S U I a J b : V) :=
  M.TraceUltra S (M.Mass S U) ∧ h.Closures S ∧
  (∀ X p, M.Internal X p → h.GuardAD p) ∧
  ∃ D q L, h.Degrees D q L ∧
    ∃ (A : h.ArrayData D q I a) (B : h.ArrayData D q J b) (T : V),
    h.Tensor S (h.space I D) U A.law T ∧
    (∀ C, M.Sub C J → ∃ K c, M.Diff J C K ∧ M.Restriction b C c ∧
      Nonempty (h.ArrayData D q C c)) ∧
    (M.RK (h.prod S (h.space I D)) (h.space J D) T B.law ↔ ∃ f, A.Witness B S U f) ∧
    (h.ObjectRight S U D q I a J b ↔ A.CodeRight B S U) ∧
    (∀ f, A.Witness B S U f ↔ ∃ v, M.MapRep _ _ f v ∧
      M.Push (h.prod S (h.space I D)) (h.space J D) T v B.law) ∧
    (∀ P : (M.El (h.prod S (h.space I D)) → M.El (h.space J D)) → Prop,
      (∀ f, ∀ hf : M.IsFun f (h.prod S (h.space I D)) (h.space J D),
        M.Push (h.prod S (h.space I D)) (h.space J D) T f B.law → P hf.eval) ↔
      ∀ f, A.Witness B S U f → P f)

theorem transfer (ad : M.Determinacy) (u : M.Ultra S U)
    (hi : M.Sub I M.N) (hj : M.Sub J M.N)
    (ha : M.IsFun a I h.tape) (hb : M.IsFun b J h.tape) :
    h.Transfer S U I a J b := by
  have flat := h.det_flat.mp ad
  have rounds := h.of_flat flat
  obtain ⟨D,q,L,d⟩ := h.degree_objects
  obtain ⟨A⟩ := h.array_data rounds d.cover hi ha
  obtain ⟨B⟩ := h.array_data rounds d.cover hj hb
  obtain ⟨T,t,_⟩ := h.tensor_exists S (h.space I D) U A.law
  exact ⟨h.mass_ultra u,h.closures S,fun _ _ => h.guarded flat,D,q,L,d,A,B,T,t,
    fun _ => B.restriction_data rounds d.cover,A.rk_iff B t,A.right_iff B rounds d.cover,
    A.witness_iff B t,A.every_iff B t⟩

end Model
end IU872.ZF.Ops

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop}

/-- Arbitrary set models of ZF + AD. No standardness, real completeness
or ambient determinacy assumption. -/
theorem transfer_8_7_2 (z : ZFAD E) {S U I a J b : V} (u : z.ops.Ultra S U)
    (hi : z.ops.Sub I z.ops.N) (hj : z.ops.Sub J z.ops.N)
    (ha : z.ops.IsFun a I z.model.tape) (hb : z.ops.IsFun b J z.model.tape) :
    z.model.Transfer S U I a J b :=
  z.model.transfer z.ad u hi hj ha hb
end IU872.ZF.ZFAD
