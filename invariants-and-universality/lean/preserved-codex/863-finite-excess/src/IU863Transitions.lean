import IU863Lookup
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

namespace Prefix
variable {G : M.obj} {C E U a b r s : Real M} {n m : N M}

open IU823FO.Machine in
def ReadsProgram (r s : Real M) (p : N M) :=
  ∃ (n k : N M) (P F : M.obj),
    p = cp n (cp k (pack M P n)) ∧ k < n ∧
    Program M n P ∧ Execution (bit r) n P F ∧ bit s = Machine.entry M F k

theorem program_of_le (h : TLe s r) : ∃ p, ReadsProgram r s p := by
  obtain ⟨_,l,k,P,F,_,v,u,w,y⟩ := (Machine.degree_order_iff _ _).mp h
  exact ⟨_,l,k,P,F,rfl,v,u,w,y⟩

theorem ReadsProgram.correct {p : N M} (h : ReadsProgram r s p) :
    TLe s r ∧ ∀ i, Result (bit r) p i (bit s i) := by
  obtain ⟨l,k,P,F,e,v,u,w,y⟩ := h
  exact ⟨(Machine.degree_order_iff _ _).mpr ⟨_,l,k,P,F,rfl,v,u,w,y⟩,
    fun i => ⟨l,k,P,F,e,v,u,w,congrFun y i⟩⟩

theorem ReadsProgram.unique {p : N M} (h : ReadsProgram r s p)
    (v : ReadsProgram r b p) : b = s :=
  Real.by_bit (fun j => result_unique (h.correct.2 j) (v.correct.2 j))

/- The oracle varies over parent records. The graph and every
register in each finite execution remain sets of this model. -/
open IU823FO.Machine in
theorem rowV {o : Γ → Fn M} (u : FnV A o)
    (v : V A f) (c : Num A i) (q : Num A j) :
    D A (fun t => Row (o t) (f t) (i t) (j t) (Machine.entry M (f t) (i t))) := by
  obtain ⟨p,h,rfl⟩ := u.repr
  unfold Row Machine.entry; fx

theorem executionV {o : Γ → Fn M} (u : FnV A o)
    (v : Num A i) (h : V A f) (w : V A g) :
    D A (fun t => Machine.Execution (o t) (i t) (f t) (g t)) := by
  unfold Machine.Execution
  apply D.allN; apply D.imp; · fg
  apply D.and
  · unfold Machine.entry; fg
  · apply rowV u.up <;> fg

theorem programD (v : RV A x) (w : RV A y) (p : Num A i) :
    D A (fun a => ReadsProgram (x a) (y a) (i a)) := by
  unfold ReadsProgram
  apply D.exN; apply D.exN; apply D.ex; apply D.ex
  apply D.and; · unfold pack; fx
  apply D.and; · fo
  apply D.and; · unfold Machine.Program Sets.atPair; fx
  apply D.and; · apply executionV v.bit.up.up.up.up <;> fo
  apply D.fnEq
  apply Num.eq (bitD w.up.up.up.up.up (Num.norm (V.last _)))
  unfold Machine.entry; fx

def Packet (G : M.obj) (C E : Real M) (n : N M) (r a : Real M) (p : N M) :=
  ∃ j, j < n ∧ degree r = degree (recd G a j) ∧
    lo p = label G C E a j ∧ ReadsProgram r (recd G a j) (hi p)

def ticket (G : M.obj) (C E : Real M) (n : N M) (r a : Real M) :=
  minim (Packet G C E n r a)

theorem packetD (G : M.obj) (C E : Real M) (n : N M)
    (v : RV A x) (w : RV A y) (p : Num A i) :
    D A (fun a => Packet G C E n (x a) (y a) (i a)) := by
  apply D.exN
  let j := Num.norm (V.last A)
  let q := recdD G w.up j
  exact (j.lt (Num.const _)).and (((V.degree v.up).eq (V.degree q)).and
    ((p.up.lo.eq (labelD _ _ _ w.up j)).and (programD v.up q p.up.hi)))

theorem ticketD (G : M.obj) (C E : Real M) (n : N M) (v : RV A x) (w : RV A y) :
    Num A (fun a => ticket G C E n (x a) (y a)) :=
  minD (P:=fun a => Packet G C E n (x a) (y a))
    (packetD _ _ _ _ v.up w.up (Num.norm (V.last _)))

theorem packet_exists (d : Borel G C) (v : Match E G n) {i : N M}
    (h : Tagged E G n a r i) (t : Good E b) (e : degree a = degree b) :
    Packet G C E n r b (ticket G C E n r b) := by
  obtain ⟨l,q,y,u,rfl⟩ := h
  obtain ⟨j,p,f,_⟩ := v a b y (out G b) l t u (out_rel d b) e i q
  obtain ⟨z,w⟩ := program_of_le ((degree_eq _ _).mp f).2
  apply (min_spec (P:=Packet G C E n (col y i) b)
    (fun j => packetD _ _ _ _ (RV.const _) (RV.const _) j) ?_).1
  refine ⟨cp (label G C E b j) z,j,p,f,lo_cp _ _,?_⟩
  rw [hi_cp]; exact w

def Moves (M : Model.{u}) (T : N M → Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {x : Γ → Real M} {i : Γ → N M},
    Num A i → RV A x → RV A (fun t => T (i t) (x t))

def instructions (G : M.obj) (C E : Real M) (n h : N M)
    (T : N M → Real M → Real M) (a : Real M) (i : N M) :=
  tab h (fun j => ticket G C E n (recd G a i) (T j a))

theorem instructionsD (G : M.obj) (C E : Real M) (n h : N M)
    {T : N M → Real M → Real M} (d : Moves M T) :
    Numeric M (instructions G C E n h T) := by
  intro Γ A x i u v
  apply Num.tab (r:=fun t j => ticket G C E n (recd G (x t) (i t)) (T j (x t))) (Num.const _)
  exact ticketD _ _ _ _ (recdD _ u v).up (d (Num.norm (V.last _)) u.up)

def step (T m j t : N M) (r : Real M) := look (lookup T m t r) j

theorem step_computable (T m j t : N M) (r : Real M) :
    Computes (bit r) (fun _ => step T m j t r) :=
  (lookup_computes _ _ _ _).look (Computes.kon _)

def Correct (G : M.obj) (C E U : Real M) (n h k T m : N M)
    (B : N M → Real M → Real M) :=
  ∀ a r i, Domain U k a → Tagged E G n a r i →
    ∀ j, j < h → Good E (B j a) → degree a = degree (B j a) →
      Packet G C E n r (B j a) (step T m j (Chart.tag G C E a r i) r)

theorem common_table (ad : AD M) (d : Borel G C) (small : Small E)
    (mch : Match E G n) (fib : CountableFibers E G n)
    {B : N M → Real M → Real M} (u : Moves M B) (h k : N M) :
    ∃ (U : Real M) (T m : N M), Bound U k ∧
      (∀ a, Domain U k a → Good E a) ∧ Correct G C E U n h k T m B := by
  have v : Numeric M (instructions G C E n h B) := instructionsD _ _ _ _ _ u
  obtain ⟨U,b,g,t⟩ := panel_domain ad G C small v k
  obtain ⟨m,T,s⟩ := make_table (n:=n) ⟨d,fib,g,t⟩ v
  refine ⟨U,T,m,b,g,fun a r i q p j l y e => ?_⟩
  have eq : r = recd G a i := by
    obtain ⟨_,_,z,w,rfl⟩ := p
    rw [recd,out_eq d w]
  subst r
  have z : Inside (fun j => ticket G C E n (recd G a i) (B j a)) :=
    graph_exists (ticketD _ _ _ _ (RV.const _) (u (Num.norm (V.root M)) (RV.const _)))
  change Packet _ _ _ _ _ _ (look (lookup T m (label G C E a i) (recd G a i)) j)
  rw [s _ _ q p.2.1,instructions,look_tab z l]
  exact packet_exists d mch p y e
end Prefix

end IU863.Labels
end
