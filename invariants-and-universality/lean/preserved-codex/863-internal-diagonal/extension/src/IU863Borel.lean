import IU863Arity
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 4200
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU863
universe u
variable {M : Model.{u}}
variable {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M}

namespace Labels
variable {f g : Real M → M.obj} {n : N M}

/-- The domain is a union of closed sets coded by one internal real. -/
def Good (E a : Real M) := ¬ AllOpen E a

theorem small_good {E : Real M} (e : Small E) : AE (Good E) := by
  apply Kraft.thin_ae
  intro k
  exact ⟨E,e k,fun _ h => (not_not.mp h) k⟩

theorem conull_domain (ad : AD M) {P : Real M → Prop} (p : Region M P) (a : AE P) :
    ∃ E, Small E ∧ ∀ r, Good E r → P r := by
  let F := fun (_ : N M) (x : Real M) => ¬ P x
  have d : ChoiceDef M F := fun _ r => (p r).neg
  obtain ⟨H,h⟩ := real_choice (P:=fun i => Cost (F i) i) ad
    (fun i v => costD (F:=F) d i i v) ((ae_iff_thin P).mp a)
  let u := Num.norm (V.root M)
  obtain ⟨E,e⟩ := mark_set (fun i w => Mark (entry M H i) i w)
    (markD (entryD (V.const _) u.lo) u.lo u.hi)
  refine ⟨E,?_,fun a v => ?_⟩
  · apply (small_iff _).mpr
    intro i m
    have z : Hit E i m = Hit (entry M H i) i m := by
      funext w; simp only [Hit,e]
    rw [charge,z]
    exact (bound_iff _ _).mp (h i).1 m
  · apply Classical.byContradiction
    intro q
    apply v
    intro i
    obtain ⟨w,u,t⟩ := (h i).2 a q
    exact ⟨w,(e _ _).mpr u,t⟩

def LiftPair (g : Real M → M.obj) (n : N M) (z : M.obj) :=
  ∃ r y : Real M, z = M.ordered r.v y.v ∧
    ((∃ s, Enumerate (g r) n s) → Enumerate (g r) n y)

theorem lift_relation (hg : DMap g) (n : N M) :
    ∃ R, Typed M R ∧ Total M R ∧ ∀ r y : Real M,
      Rel R r y → (∃ s, Enumerate (g r) n s) → Enumerate (g r) n y := by
  have d : D (base M) (LiftPair g n) := by
    apply D.exR; apply D.exR; apply D.and
    · fr
    let r := RV.view (V.last (base M))
    let a := Field.graph hg.1 r
    apply D.imp
    · apply D.exR; exact enumD a.up.up (Num.const _) (RV.view (V.last _))
    · exact enumD a.up (Num.const _) (RV.view (V.last _))
  let X := M.power M.omega
  obtain ⟨R,e⟩ := sep (M.power (M.power X)) d
  refine ⟨R,?_,?_,?_⟩
  · intro z h
    obtain ⟨a,b,k,_⟩ := ((e _).mp h).2
    exact ⟨a,b,k⟩
  · intro r
    have w : ∃ y, (∃ s, Enumerate (g r) n s) → Enumerate (g r) n y := by
      by_cases h : ∃ s, Enumerate (g r) n s
      · exact ⟨h.choose,fun _ => h.choose_spec⟩
      · exact ⟨r,fun p => (h p).elim⟩
    obtain ⟨y,v⟩ := w
    exact ⟨y,(e _).mpr ⟨IU863.pair_bound (M:=M)
      ((M.power_spec _ _).mpr r.sub) ((M.power_spec _ _).mpr y.sub),r,y,rfl,v⟩⟩
  · intro r y h
    obtain ⟨a,b,k,u⟩ := ((e _).mp h).2
    obtain ⟨l,m⟩ := op_inj (M:=M) k
    rw [Real.ext l,Real.ext m]; exact u

/-- The same-model local selector and exceptional cover for all labels
simultaneously. The graph has total domain even off the good set. -/
theorem borel_lift (ad : AD M) (hg : DMap g)
    (u : AE (fun r => ∃ s, Enumerate (g r) n s)) :
    ∃ (G : M.obj) (C E : Real M), Borel G C ∧ Small E ∧ AE (Good E) ∧
      ∀ r y, Good E r → Rel G r y → Enumerate (g r) n y := by
  obtain ⟨R,t,b,h⟩ := lift_relation hg n
  obtain ⟨G,C,U,d,s,v⟩ := printed_local_selection_measure_821 M ad R t b
  have z : Region M (fun r => (∃ y, Enumerate (g r) n y) ∧ Good U r) := by
    intro Γ A x w
    apply D.and
    · apply D.exR
      exact enumD (Field.graph hg.1 w.up) (Num.const _) (RV.view (V.last _))
    · exact (allOpenD (RV.const _) w).neg
  obtain ⟨E,e,p⟩ := conull_domain ad z (u.both (small_good s))
  refine ⟨G,C,E,d,e,small_good e,fun r y a k => ?_⟩
  exact h _ _ (v r y (p r a).2 k) (p r a).1

/-- Uniform numerical coverage of all input reals below a fixed degree.
The table is one real of M, even in externally ill-founded models. -/
theorem list_inputs (x : Real M) :
    ∃ t : Real M, ∀ r, TLe r x → ∃ i, col t i = r := by
  let b := roster (bit x)
  have k := roster_internal (bitIn x)
  refine ⟨tape b,fun r h => ?_⟩
  obtain ⟨i,e⟩ := roster_hit h
  refine ⟨i, Real.by_bit (fun j => ?_)⟩
  rw [col_bit,k.bit_tape,← e j,bit_bool]

def Tagged (E : Real M) (G : M.obj) (n : N M) (a r : Real M) (i : N M) :=
  Good E a ∧ i < n ∧ ∃ y, Rel G a y ∧ col y i = r

def CountableFibers (E : Real M) (G : M.obj) (n : N M) :=
  ∀ x : Real M, ∃ t : Real M, ∀ a r i,
    Tagged E G n a r i → degree r = degree x →
      ∃ p : N M, col t (lo p) = a ∧ hi p = i

def Match (E : Real M) (G : M.obj) (n : N M) :=
  ∀ a b y z, Good E a → Good E b → Rel G a y → Rel G b z →
    degree a = degree b → ∀ i, i < n →
      ∃ j, j < n ∧ degree (col y i) = degree (col z j) ∧
        ∀ k, k < n → degree (col y i) = degree (col z k) → k = j

/-- Exact local analytic obstruction. Every entry misses the input,
even though the finite list matches under every change of representative
and the inverse image of each full output degree is countable. -/
def Undecoded (M : Model.{u}) (n : N M) (G : M.obj) (C E : Real M) :=
  0 < n ∧ Borel G C ∧ Small E ∧ AE (Good E) ∧
  (∀ t : Real M, ∃ a, Good E a ∧ ¬ TLe a t) ∧
  (∀ a y, Good E a → Rel G a y →
    ∀ i j, i < n → j < n → degree (col y i) = degree (col y j) → i = j) ∧
  Match E G n ∧ CountableFibers E G n ∧
  (∀ a b r s i j, Tagged E G n a r i → Tagged E G n b s j →
    degree r = degree s → degree a = degree b) ∧
  ∀ a r i, Tagged E G n a r i → ¬ TLe a r

theorem localize (ad : AD M) (hf : DMap f) (ht : DegreeValued f) (hp : Push f)
    {b c : Real M} (hg : DMap g) (fin : ∀ a, FiniteSet (M:=M) (g a))
    (fib : ∀ a z, M.mem z (g a) → ∃ x, z = degree x ∧ Fiber f b a (join c a) x)
    (above : ∀ x, TLe b x → Failure f x) (pos : AE (fun a => g a ≠ M.empty)) :
    ∃ (n : N M) (G : M.obj) (C E : Real M), Undecoded M n G C E ∧
      ∀ a r i, Tagged E G n a r i → Fiber f b a (join c a) r := by
  obtain ⟨n,hn,h⟩ := uniform_arity ad hf ht hp hg fin
    (fun r z hz => by obtain ⟨x,e,_⟩ := fib r z hz; exact ⟨x,e⟩) pos
  obtain ⟨G,C,E,d,s,v,en⟩ := borel_lift ad hg h
  have mem (a r i) (m : Tagged E G n a r i) : M.mem (degree r) (g a) := by
    obtain ⟨e,hi,y,p,rfl⟩ := m
    exact ((en a y e p).2 _).mpr ⟨i,hi,rfl⟩
  have entry (a r i) (m : Tagged E G n a r i) : Fiber f b a (join c a) r := by
    obtain ⟨x,e,hx,q,w⟩ := fib _ _ (mem _ _ _ m)
    obtain ⟨j,k⟩ := (degree_eq _ _).mp e
    refine ⟨hx.trans k,(hf.2 _ _ e).trans q,Eq.trans ?_ w⟩
    exact (degree_eq _ _).mpr
      ⟨join_le (j.trans (join_l _ _)) (join_r _ _),
       join_le (k.trans (join_l _ _)) (join_r _ _)⟩
  refine ⟨n,G,C,E,⟨hn,d,s,v,?_,fun a y h p => (en a y h p).1,?_,?_,?_,?_⟩,entry⟩
  · intro t
    apply Classical.byContradiction
    intro h
    have u := v.both (lower_cone_null t)
    obtain ⟨_,k⟩ := ((hp M.empty).mpr (u.mono (fun a w => (h ⟨a,w⟩).elim))).some
    exact M.empty_spec _ k
  · intro a b y z u w p q e i hi
    have t := mem a _ i ⟨u,hi,y,p,rfl⟩
    rw [hg.2 _ _ e] at t
    obtain ⟨j,l,k⟩ := ((en b z w q).2 _).mp t
    exact ⟨j,l,k,fun _ h t => (en b z w q).1 _ _ h l (t.symm.trans k)⟩
  · intro x
    obtain ⟨r,hr⟩ := ht x
    obtain ⟨t,u⟩ := list_inputs r
    refine ⟨t,fun a y i h e => ?_⟩
    obtain ⟨z,eq,_,k,_⟩ := fib _ _ (mem _ _ _ h)
    have d' := k.symm.trans ((hf.2 z x (eq.symm.trans e)).trans hr)
    obtain ⟨j,l⟩ := u a ((degree_eq _ _).mp d').1
    exact ⟨cp j i,by rw [lo_cp,l],hi_cp _ _⟩
  · intro a b r s i j p q e
    exact (entry _ _ _ p).2.1.symm.trans ((hf.2 _ _ e).trans (entry _ _ _ q).2.1)
  · intro a r i m
    exact above r (entry _ _ _ m).1 a (entry _ _ _ m).2.1

/-- The same map f would yield bad lists arbitrarily far up the order.
The lifted columns themselves, not just some representatives, still
belong to the exact inverse fiber with this b and this fixed c. -/
theorem cofinal_of_counterexample (M : Model.{u}) (bad : ¬ IU863.Printed M) :
    AD M ∧ ∃ f : Real M → M.obj, DMap f ∧ DegreeValued f ∧ Push f ∧
    ∀ w : Real M, ∃ (b c : Real M) (n : N M) (G : M.obj) (C E : Real M),
      TLe w b ∧ (∀ x, TLe b x → Failure f x) ∧ Undecoded M n G C E ∧
      ∀ a r i, Tagged E G n a r i → Fiber f b a (join c a) r := by
  have ad : AD M := Classical.byContradiction (fun h => bad (fun a => (h a).elim))
  refine ⟨ad,?_⟩
  apply Classical.byContradiction
  intro no
  apply bad
  intro _ f hf ht hp
  have p := mt (fun q => Exists.intro f (And.intro hf (And.intro ht (And.intro hp q)))) no
  obtain ⟨w,hw⟩ := not_forall.mp p
  obtain ⟨v,hv⟩ := noncomputation ad hf ht hp
  refine ⟨join w v,fun b hb => ⟨inverse_fibers_nonempty ad hf ht hp b,?_⟩⟩
  rintro c ⟨h,hh,u⟩
  have above : ∀ x, TLe b x → Failure f x :=
    fun x hx => hv x (((join_r w v).trans hb).trans hx)
  obtain ⟨n,G,C,E,s,t⟩ := localize ad hf ht hp (b:=b) (c:=c)
    (trim_dmap hf hh b c) (trim_finite f h b c) (fun _ _ => trim_mem)
    above (trim_nonempty (f:=f) (b:=b) (c:=c) (h:=h) u)
  exact hw ⟨b,c,n,G,C,E,(join_l w v).trans hb,above,s,t⟩

theorem undecoded_of_counterexample (M : Model.{u}) (bad : ¬ IU863.Printed M) :
    AD M ∧ ∃ (n : N M) (G : M.obj) (C E : Real M), Undecoded M n G C E := by
  obtain ⟨ad,_,_,_,_,u⟩ := cofinal_of_counterexample M bad
  obtain ⟨_,_,n,G,C,E,_,_,s,_⟩ := u ⟨M.empty,fun _ h => (M.empty_spec _ h).elim⟩
  exact ⟨ad,n,G,C,E,s⟩
end Labels

end IU863
end
