import IU8101BorelDef

/-! Simultaneous families of enumerations. A single real in the slots
field of the public enumeration determines each totalized graph. Choice
is applied to reals and the original graphs are recovered uniquely. -/
open IU16410 IU823FO IU8111 IU8111DC.LN
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

theorem graphRawD {r : Γ → Real M} {i : Γ → N M} {z : Γ → M.obj}
    (h : RV A r) (n : Num A i) (v : V A z) :
    D A (fun t => graphRaw (r t) (i t) (z t)) :=
  (IU8111DC.isolatedD h (fstD v) n.lo n.hi).and
    ((sndD v).eq (IU8111DC.realD (IU8111DC.isolatedBranchD h (fstD v) n.lo n.hi)).v)

theorem firstRawD {r : Γ → Real M} {i : Γ → N M} {z : Γ → M.obj}
    (h : RV A r) (n : Num A i) (v : V A z) :
    D A (fun t => firstRaw (r t) (i t) (z t)) := by
  apply D.and (graphRawD h n v)
  apply D.allN
  let j := Num.norm (V.last A)
  exact (j.lt n.up).imp (graphRawD h.up j v.up).neg

def realValue (M : Model.{u}) (X Dm C I : M.obj) (r : Real M) (i : N M) (x : M.obj) :=
  pick x fun y => M.mem y (Part M X I) ∧ firstRaw r i
    ((triple M).addr (play (packed M Dm C I x),packed M Dm C I y))

theorem realValueV (X Dm C : M.obj) {I x : Γ → M.obj} {r : Γ → Real M} {i : Γ → N M}
    (a : V A I) (h : RV A r) (n : Num A i) (v : V A x) :
    V A (fun t => realValue M X Dm C (I t) (r t) (i t) (x t)) := by
  have w : RV A (fun t => packed M Dm C (I t) (x t)) :=
    packV (V.const _) (V.const _) a v
  have g := w.bit.graph.ord (V.const (graphOf (M:=M) (fun _ => 0)))
  unfold realValue
  apply V.pick v
  exact ((V.last A).mem (partV X a.up)).and (firstRawD h.up n.up
    (g.up.ord (packV (V.const Dm) (V.const C) a.up (V.last A))))

def Names (M : Model.{u}) (X Dm C E I : M.obj) (r : Real M) (F : M.obj) :=
  IU8111DC.Well r ∧ Enumerates M X Dm E I F ∧
    ∀ i : N M, ∀ x, M.mem x (Part M X I) →
      read M (read M F i.v) x = realValue M X Dm C I r i x

theorem namesD (X Dm C E : M.obj) {I F : Γ → M.obj} {r : Γ → Real M}
    (a : V A I) (h : RV A r) (v : V A F) :
    D A (fun t => Names M X Dm C E (I t) (r t) (F t)) := by
  apply D.and (IU8111DC.wellD h)
  apply D.and (enumeratesD X Dm E a v)
  apply D.allN
  apply D.all
  let j := (Num.norm (V.last A)).up
  let x := V.last A.up
  exact (x.mem (partV X a.up.up)).imp (((v.up.up.rd j.v).rd x).eq
    (realValueV _ _ _ a.up.up h.up.up j x))

variable {X Dm C R E I F G L : M.obj} {r : Real M}

theorem names_unique (p : Names M X Dm C E I r F) (q : Names M X Dm C E I r G) : F = G := by
  apply On.ext p.2.1.1 q.2.1.1
  intro j hj
  let i : N M := ⟨j,hj⟩
  exact On.ext (p.2.1.2.1 i).1 (q.2.1.2.1 i).1 fun x hx =>
    (p.2.2 i x hx).trans (q.2.2 i x hx).symm

theorem named_exists (ad : AD M) (h : CBER M X Dm C R E) {n : N M}
    (a : M.sub I (initial M n.v)) : ∃ r : Real M, ∃ F, Names M X Dm C E I r F := by
  obtain ⟨G,H,F,e,k,w⟩ := total_graphs ad h a
  obtain ⟨r,b,_,_,v,_⟩ := e.slots
  refine ⟨r,F,b,k,fun i x hx => (w i x hx).trans ?_⟩
  unfold value realValue
  apply congrArg (pick x)
  exact funext fun y => propext (and_congr Iff.rfl
    (v i (play (packed M Dm C I x)) (packed M Dm C I y)))

def named (M : Model.{u}) (X Dm C E I : M.obj) (r : Real M) :=
  pick M.empty (Names M X Dm C E I r)

theorem namedV (X Dm C E : M.obj) {I : Γ → M.obj} {r : Γ → Real M}
    (a : V A I) (h : RV A r) :
    V A (fun t => named M X Dm C E (I t) (r t)) := by
  unfold named
  apply V.pick (V.const _)
  exact namesD _ _ _ _ a.up h.up (V.last _)

/-- Any given internal list of internally finite subblocks. The
enumerations and the names are both single internal objects. -/
theorem uniform_enumerations (ad : AD M) (h : CBER M X Dm C R E)
    (L : M.obj) (a : ∀ j : N M, ∃ n : N M, M.sub (read M L j.v) (initial M n.v)) :
    ∃ K T, On M M.omega T ∧ ∀ j : N M,
      Names M X Dm C E (read M L j.v) (IU821FO.entry M K j) (read M T j.v) := by
  let P := fun (j : N M) (r : Real M) => ∃ F, Names M X Dm C E (read M L j.v) r F
  have d : IU821FO.ChoiceDef M P := by
    intro Δ W j r n v
    apply D.ex
    exact namesD _ _ _ _ ((V.const L).rd n.up.v) v.up (V.last _)
  have ex (j) : ∃ r, P j r := by
    obtain ⟨_,u⟩ := a j
    exact named_exists ad h u
  obtain ⟨K,k⟩ := IU821FO.real_choice ad d ex
  let f := fun j : N M => named M X Dm C E (read M L j.v) (IU821FO.entry M K j)
  let j := Num.norm (V.root M)
  obtain ⟨T,t⟩ := IU641.FO.seq_exists (x:=f)
    (namedV X Dm C E ((V.const L).rd j.v) (IU821FO.entryD (V.const K) j))
  refine ⟨K,T,(on_omega M T).mpr ?_,fun i => ?_⟩
  · rw [show (fun i : N M => read M T i.v) = f from funext (IU641.FO.seq_read t)]
    exact t
  · obtain ⟨F,m⟩ := k i
    have w : f i = F := pick_spec (p:=Names M X Dm C E (read M L i.v) (IU821FO.entry M K i))
      m (fun _ l => names_unique l m)
    rw [IU641.FO.seq_read t,w]
    exact m

end IU8101.FO
