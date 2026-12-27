import IU863Omission
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option maxRecDepth 4800

open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863.Labels
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {x y z : Γ → Real M} {f g : Γ → M.obj}

namespace Masking
open Prefix
variable {G W : M.obj} {C E U a b r s : Real M} {n k h T m : N M}

def mark (a r : Real M) (t : N M) := M.ordered (M.ordered a.v r.v) t.v
def At (W : M.obj) (a r : Real M) (t : N M) := M.mem (mark a r t) W

theorem atD (W : M.obj) (v : RV A x) (w : RV A y) (p : Num A i) :
    D A (fun z => At W (x z) (y z) (i z)) :=
  ((v.v.ord w.v).ord p.v).mem (V.const _)

theorem node_set (G : M.obj) (C E : Real M) (n : N M) :
    ∃ W, ∀ a r t, At W a r t ↔ Node G C E n a r t := by
  let Y := M.power (M.power (M.power M.omega))
  let Z := M.sUnion (M.pair Y M.omega)
  let P := fun z => ∃ a r t, z = mark a r t ∧ Node G C E n a r t
  have d : D (base M) P := by
    apply D.exR; apply D.exR; apply D.exN
    let a := (RV.view (V.last (base M))).up.up
    let r := (RV.view (V.last (base M).up)).up
    let t := Num.norm (V.last (base M).up.up)
    apply D.and ((V.root M).up.up.up.eq ((a.v.ord r.v).ord t.v))
    apply D.exN
    let j := Num.norm (V.last (base M).up.up.up)
    exact (taggedD _ _ _ a.up r.up j).and ((Chart.tagD _ _ _ a.up r.up j).eq t.up)
  obtain ⟨W,z⟩ := sep (M.power (M.power Z)) d
  refine ⟨W,fun a r t => ⟨fun u => ?_,fun v => ?_⟩⟩
  · obtain ⟨b,s,j,q,p⟩ := ((z _).mp u).2
    obtain ⟨w,y⟩ := op_inj (M:=M) q
    obtain ⟨e,f⟩ := op_inj (M:=M) w
    rwa [Real.ext e,Real.ext f,N.ext y]
  · refine (z _).mpr ⟨IU863.pair_bound (M:=M) ?_ ?_,a,r,t,rfl,v⟩
    · exact (M.union_spec _ _).mpr ⟨Y,(M.pair_spec _ _ _).mpr (.inl rfl),
        IU863.pair_bound (M:=M) ((M.power_spec _ _).mpr a.sub) ((M.power_spec _ _).mpr r.sub)⟩
    exact (M.union_spec _ _).mpr
      ⟨M.omega,(M.pair_spec _ _ _).mpr (.inr rfl),t.ok⟩

/-- The finite table determines child tags and the actual program
indices. Neither the source list nor an inverse oracle occurs here. -/
def Run (W : M.obj) (U : Real M) (k h T m : N M) :=
  ∀ a r t, Domain U k a → At W a r t → lo t = bit a 0 ∧
    ∀ j, j < h → Domain U k (move j a) →
      ∃ s, At W (move j a) s (lo (step T m j t r)) ∧
        degree r = degree s ∧ ReadsProgram r s (hi (step T m j t r))

/-- Root records are from one output degree, and even their join
fails to recover the masked half of the input. -/
def Lost (W : M.obj) (U : Real M) (k : N M) (a : Real M) :=
  Domain U k a ∧ Domain U k (mask a) ∧
    ∃ r s i j, At W a r i ∧ At W (mask a) s j ∧ degree r = degree s ∧
      ¬ TLe (right a) (join r s)

theorem lostD (W : M.obj) (U : Real M) (k : N M) :
    Region M (Lost W U k) := by
  intro Γ A x v
  apply D.and (domainD _ _ v)
  apply D.and (domainD _ _ (maskD v))
  apply D.exR; apply D.exR; apply D.exN; apply D.exN
  let a := v.up.up.up.up
  let r := (RV.view (V.last A)).up.up.up
  let s := (RV.view (V.last A.up)).up.up
  exact (atD _ a r (Num.norm (V.last _)).up).and
    ((atD _ (maskD a) s (Num.norm (V.last _))).and
      (((V.degree r).eq (V.degree s)).and (D.TLe (rightD a) (r.join s)).neg))

theorem omission_lost (r : ∀ a x t, At W a x t ↔ Node G C E n a x t)
    (p : Omission G E U n k a) : Lost W U k a := by
  obtain ⟨q,v,x,y,i,j,u,t,d,e⟩ := p
  exact ⟨q,v,x,y,_,_,(r _ _ _).mpr ⟨i,u,rfl⟩,(r _ _ _).mpr ⟨j,t,rfl⟩,d,e⟩

theorem run_of_table (d : Borel G C) (f : CountableFibers E G n)
    (r : ∀ a x t, At W a x t ↔ Node G C E n a x t)
    (z : Correct G C E U n h k T m move) (g : ∀ a, Domain U k a → Good E a) :
    Run W U k h T m := by
  intro a x t p v
  have l := (r _ _ _).mp v
  refine ⟨l.leading d f,fun j y q => ?_⟩
  obtain ⟨s,b,u,h⟩ := l.child d z g y p q
  exact ⟨s,(r _ _ _).mpr b,u,h⟩

/-- All shifts, every degree and every numerical length use this one
model. The same tagged relation works for every requested accuracy
and every finite branching number. -/
def FailingTables (M : Model.{u}) (W : M.obj) :=
  ∀ h k : N M, ∃ (U : Real M) (T m : N M),
    Bound U (S (S (S (S k)))) ∧ Run W U (S (S (S (S k)))) h T m ∧
      ¬Thin (Lost W U (S (S (S (S k))))) (S (S (S 0)))

theorem failing_tables (ad : AD M) (v : Undecoded M n G C E) :
    ∃ W, (∀ a r t, At W a r t ↔ Node G C E n a r t) ∧ FailingTables M W := by
  obtain ⟨W,r⟩ := node_set G C E n
  have orig := v
  obtain ⟨_,d,e,_,_,_,match',f,_⟩ := v
  refine ⟨W,r,fun h k => ?_⟩
  obtain ⟨U,T,m,b,g,u⟩ := common_table ad d e match' f (moveD M) h (S (S (S (S k))))
  exact ⟨U,T,m,b,run_of_table d f r u g,
    fun z => omissions_large orig b g (z.sub (fun _ => omission_lost r))⟩

def Constrained (f : Real M → M.obj) (W : M.obj) (b c : Real M) :=
  ∀ a r t, At W a r t → Fiber f b a (join c a) r

theorem constrained (r : ∀ a x t, At W a x t ↔ Node G C E n a x t)
    {f : Real M → M.obj} {b c : Real M}
    (v : ∀ a x i, Tagged E G n a x i → Fiber f b a (join c a) x) :
    Constrained f W b c := by
  intro a x t w
  obtain ⟨i,u,_⟩ := (r _ _ _).mp w
  exact v _ _ _ u
end Masking

/-- Specialization at the actual fixed parameter of the alleged
selector and the actual failure cone from the retained reduction. -/
theorem tables_of_selector {f h : Real M → M.obj} {b c : Real M}
    (ad : AD M) (hf : DMap f) (ht : DegreeValued f) (hp : Push f)
    (above : ∀ x, TLe b x → Failure f x) (hh : DMap h) (s : AE (Success f h b c)) :
    ∃ W, Masking.Constrained f W b c ∧ Masking.FailingTables M W := by
  obtain ⟨_,_,_,_,d,e⟩ := localize ad hf ht hp (b:=b) (c:=c)
    (trim_dmap hf hh b c) (trim_finite f h b c) (fun _ _ => trim_mem)
    above (trim_nonempty s)
  obtain ⟨W,r,u⟩ := Masking.failing_tables ad d
  exact ⟨W,Masking.constrained r e,u⟩

theorem cofinal_tables (M : Model.{u}) (bad : ¬ IU863.Printed M) :
    AD M ∧ ∃ f : Real M → M.obj, DMap f ∧ DegreeValued f ∧ Push f ∧
      ∀ w : Real M, ∃ (b c : Real M) (W : M.obj),
        TLe w b ∧ (∀ x, TLe b x → Failure f x) ∧
        Masking.Constrained f W b c ∧ Masking.FailingTables M W := by
  obtain ⟨ad,f,hf,ht,hp,h⟩ := cofinal_of_counterexample M bad
  refine ⟨ad,f,hf,ht,hp,fun w => ?_⟩
  obtain ⟨b,c,_,_,_,_,l,e,d,q⟩ := h w
  obtain ⟨W,r,u⟩ := Masking.failing_tables ad d
  exact ⟨b,c,W,l,e,Masking.constrained r q,u⟩

end IU863.Labels
end
