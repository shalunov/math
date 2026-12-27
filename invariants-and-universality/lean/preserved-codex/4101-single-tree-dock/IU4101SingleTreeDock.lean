import IU4101SingleMatching
import IU4102TreeReindex
import IU4102InternalBanks

open IU16410 IU823FO IU4101ADRecoding IU4101RawPayload IU4101SingleMatching
open IU4101ChartLift IU4102.Native Classical
noncomputable section
namespace IU4101SingleTreeDock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 10000000
set_option maxRecDepth 8500

local instance instModelMem (M : Model.{u}) : Membership M.obj M.obj := membership M

def SameRank (i j : N M) := lo i = lo j

def Parent (a L W I : M.obj) (i j : N M) :=
  PhysicalParent M.omega a L W (rank I (lo i)) (hi i).v (rank I (lo j)) (hi j).v

theorem parent_code {a L W I : Γ → M.obj} (da : V A a) (dL : V A L) (dW : V A W)
    (dI : V A I) {i j : Γ → N M} (di : Num A i) (dj : Num A j) :
    D A (fun x => Parent (a x) (L x) (W x) (I x) (i x) (j x)) := by
  let p := fun n => match n with
    | 0 => fun _ => M.omega
    | 1 => a
    | 2 => L
    | 3 => W
    | 4 => fun x => rank (I x) (lo (i x))
    | 5 => fun x => (hi (i x)).v
    | 6 => fun x => rank (I x) (lo (j x))
    | _ + 7 => fun x => (hi (j x)).v
  have hp (n : Nat) : V A (p n) := by
    rcases n with _|_|_|_|_|_|_|n
    · exact V.const _
    · exact da
    · exact dL
    · exact dW
    · exact rank_code dI di.lo
    · exact di.hi.v
    · exact rank_code dI dj.lo
    · exact dj.hi.v
  exact (IU4101RawCoordinates.of_formula (physicalParentF 0 1 2 3 4 5 6 7) hp).congr
    (fun x => physicalParentS (fun n => p n x) 0 1 2 3 4 5 6 7)

theorem actual_parent_matrices (a L W I : M.obj) :
    ∃ Tags Edges, IU4101.Matrix M.omega Tags ∧ IU4101.Matrix M.omega Edges ∧
      (∀ i j : N M, pairVal Tags i j ↔ SameRank i j) ∧
      ∀ i j : N M, pairVal Edges i j ↔ Parent a L W I i j := by
  obtain ⟨T,gT,eT⟩ := IU4101Dictionary.actual_matrix (SameRank (M:=M))
    (fun {_ _ _ _} di dj => di.lo.eq dj.lo)
  obtain ⟨E,gE,eE⟩ := IU4101Dictionary.actual_matrix (Parent a L W I)
    (parent_code (V.const a) (V.const L) (V.const W) (V.const I))
  exact ⟨T,E,gT,gE,eT,eE⟩

def slotOut (I T i k : M.obj) :=
  hi (IU823FO.val M T (cp (idx I i) (asN M k)))

theorem slot_out_code {I T i k : Γ → M.obj}
    (dI : V A I) (dT : V A T) (di : V A i) (dk : V A k) :
    Num A (fun x => slotOut (I x) (T x) (i x) (k x)) :=
  ((FnV.rd dT).call ((Num.norm (dI.rd di)).cp (Num.norm dk))).hi

def slotRow (I T i : M.obj) :=
  graphSet M.omega (fun k => (slotOut I T i k).v)

theorem slot_row_code {I T i : Γ → M.obj} (dI : V A I) (dT : V A T) (di : V A i) :
    V A (fun x => slotRow (I x) (T x) (i x)) :=
  graphSet_code (V.const M.omega) (slot_out_code dI.up dT.up di.up (V.last A)).v

/-- Unflatten the numerical finite-matching union into genuine
    rankwise slot maps. The inherited parent incidence table makes
    the actual result a physical-tree action, not just a permutation
    of encoded slots. -/
theorem actual_tree_action {a L W I T : M.obj}
    (ih : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (iinj : ∀ i j k, IU4102.val I i k → IU4102.val I j k → i = j)
    (tg : IU4102.graph T (IU4102.el M.omega) (IU4102.el M.omega))
    (surj : ∀ j, M.mem j M.omega → ∃ i, IU4102.val T i j)
    (inj : ∀ i j k, IU4102.val T i k → IU4102.val T j k → i = j)
    (rad : ∀ i j : N M, IU4102.val T i.v j.v → SameRank i j)
    (adj : ∀ i j k l : N M, IU4102.val T i.v j.v → IU4102.val T k.v l.v →
      (Parent a L W I i k ↔ Parent a L W I j l)) :
    ∃ U, TreeAction M.omega a L W U ∧
      ∀ i, M.mem i a → ∀ k l : N M,
        IU4102.rel U i k.v l.v ↔ IU4102.val T (cp (idx I i) k).v (cp (idx I i) l).v := by
  have out (i : M.obj) (k : N M) : IU4102.val T (cp (idx I i) k).v (cp (idx I i) (slotOut I T i k.v)).v := by
    let p := cp (idx I i) k
    let q := IU823FO.val M T p
    have h : IU4102.val T p.v (IU823FO.read M T p.v) := legal_read_old tg p.ok
    have rq : q.v = IU823FO.read M T p.v := by
      let z : N M := ⟨IU823FO.read M T p.v,(IU4103.typed tg h).2⟩
      exact congrArg N.v (asN_v z)
    have ev : IU4102.val T p.v q.v := rq.symm ▸ h
    have lq : lo q = idx I i := by
      have e := rad p q ev
      unfold SameRank at e
      exact e.symm.trans (lo_cp _ _)
    have outq : slotOut I T i k.v = hi q := by unfold slotOut q p; rw [asN_v]
    have cq : cp (idx I i) (hi q) = q :=
      (congrArg (fun x => cp x (hi q)) lq.symm).trans (IU4101DenseMixed.pair_split q)
    rw [outq,cq]
    exact ev
  have inner (i : M.obj) : SlotPermutation M.omega (slotRow I T i) ∧
      ∀ k l : N M, IU4102.val (slotRow I T i) k.v l.v ↔
        IU4102.val T (cp (idx I i) k).v (cp (idx I i) l).v := by
    obtain ⟨g,v⟩ := built_graph M.omega (P:=IU4102.el M.omega)
      (slot_out_code (V.const I) (V.const T) (V.const i) (V.root M)).v
      (fun k _ => (slotOut I T i k).ok)
    have look (k l : N M) : IU4102.val (slotRow I T i) k.v l.v ↔
        IU4102.val T (cp (idx I i) k).v (cp (idx I i) l).v := by
      refine (v _ _).trans ⟨?_,?_⟩
      · rintro ⟨_,eq⟩
        exact N.ext eq ▸ out i k
      · intro h
        have e := IU4103.unique tg h (out i k)
        exact ⟨k.ok,congrArg N.v (cp_inj (N.ext e)).2⟩
    refine ⟨⟨g,?_,?_⟩,look⟩
    · intro k l n h h'
      let k' : N M := ⟨k,(IU4103.typed g h).1⟩
      let l' : N M := ⟨l,(IU4103.typed g h').1⟩
      let n' : N M := ⟨n,(IU4103.typed g h).2⟩
      exact congrArg N.v (cp_inj (N.ext (inj _ _ _ ((look k' n').mp h) ((look l' n').mp h')))).2
    · intro l lw
      let l' : N M := ⟨l,lw⟩
      let q := cp (idx I i) l'
      obtain ⟨k,h⟩ := surj q.v q.ok
      let k' : N M := ⟨k,(IU4103.typed tg h).1⟩
      have eq : cp (idx I i) (hi k') = k' := by
        have r := rad k' q h
        unfold SameRank at r
        have nl : lo k' = idx I i := r.trans (lo_cp _ _)
        exact (congrArg (fun x => cp x (hi k')) nl.symm).trans (IU4101DenseMixed.pair_split k')
      refine ⟨(hi k').v,(look (hi k') l').mpr ?_⟩
      rw [eq]
      exact h
  obtain ⟨U,g,e⟩ := graph_exact a (slot_row_code (V.const I) (V.const T) (V.root M))
    (fun i _ => (inner i).1)
  have read (i : M.obj) (ia : M.mem i a) (k l : N M) :
      IU4102.rel U i k.v l.v ↔ IU4102.val T (cp (idx I i) k).v (cp (idx I i) l).v := by
    constructor
    · rintro ⟨τ,v,r⟩
      obtain ⟨_,rfl⟩ := (e _ _).mp v
      exact ((inner i).2 _ _).mp r
    · intro h
      exact ⟨slotRow I T i,(e _ _).mpr ⟨ia,rfl⟩,((inner i).2 _ _).mpr h⟩
  have sb : SlotBank M.omega a U := ⟨g⟩
  refine ⟨U,⟨sb,?_⟩,read⟩
  intro i j k l m n kl mn
  obtain ⟨ia,kw,lw⟩ := sb.types kl
  obtain ⟨ja,mw,nw⟩ := sb.types mn
  let k' : N M := ⟨k,kw⟩
  let l' : N M := ⟨l,lw⟩
  let m' : N M := ⟨m,mw⟩
  let n' : N M := ⟨n,nw⟩
  have iRank (i : M.obj) (ia : M.mem i a) : rank I (idx I i) = i := by
    have v := legal_read_old ih ia
    let r : N M := ⟨IU823FO.read M I i,(IU4103.typed ih v).2⟩
    change rank I (asN M r.v) = i
    rw [asN_v]
    exact IU4101RawPayload.rank_spec iinj v
  have q := adj _ _ _ _ ((read i ia k' l').mp kl) ((read j ja m' n').mp mn)
  unfold Parent at q
  simpa only [lo_cp,hi_cp,iRank i ia,iRank j ja] using q

/-- The model-native least matching now docks into the actual
    all-height physical action: no token-to-tree equality is assumed. -/
theorem matching_tree_action {a L W I : M.obj}
    (ih : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (iinj : ∀ i j k, IU4102.val I i k → IU4102.val I j k → i = j)
    {Cert : N M → N M → Prop} (defn : Definable Cert) (start : N M)
    (initial : IU4101SingleMatching.Consistent start ∧ (∀ i j, Meets start i j → SameRank i j) ∧
      ∀ i j k l, Meets start i j → Meets start k l →
        (Parent a L W I i k ↔ Parent a L W I j l))
    (extensions : ∀ i w,
      (IU4101SingleMatching.Consistent w ∧ (∀ k l, Meets w k l → SameRank k l) ∧
        ∀ k l u v, Meets w k l → Meets w u v → (Parent a L W I k u ↔ Parent a L W I l v)) →
      ∃ t, Pre w t ∧
        (IU4101SingleMatching.Consistent t ∧ (∀ k l, Meets t k l → SameRank k l) ∧
          ∀ k l u v, Meets t k l → Meets t u v → (Parent a L W I k u ↔ Parent a L W I l v)) ∧
        Cover t i ∧ Cert i t) :
    ∃ Tags Edges T U, TreeAction M.omega a L W U ∧
      (∀ i w, IU4102.val Tags i.v w.v ↔ SameRank i w) ∧
      (∀ i w, IU4102.val Edges i.v w.v ↔ Parent a L W I i w) ∧
      (∀ i j : N M, IU4102.val T i.v j.v ↔ UnionMatch (chain Tags Edges Edges Cert start) i j) ∧
      (∀ i j : N M, IU4102.val T i.v j.v → SameRank i j) ∧
      (∀ i, Cert i (chain Tags Edges Edges Cert start (S i))) ∧
      ∀ i, M.mem i a → ∀ k l : N M,
        IU4102.rel U i k.v l.v ↔ IU4102.val T (cp (idx I i) k).v (cp (idx I i) l).v := by
  obtain ⟨Tags,Edges,mt,me,ts,es⟩ := actual_parent_matrices a L W I
  have legal (w : N M) : Legal Tags Edges Edges w ↔
      IU4101SingleMatching.Consistent w ∧ (∀ i j, Meets w i j → SameRank i j) ∧
        ∀ i j k l, Meets w i j → Meets w k l →
          (Parent a L W I i k ↔ Parent a L W I j l) := by
    unfold Legal
    simp only [pairVal] at *
    simp only [ts,es]
  have ext (i w : N M) (good : Legal Tags Edges Edges w) :
      ∃ t, Next Tags Edges Edges Cert i w t := by
    obtain ⟨t,p,q,c,s⟩ := extensions i w ((legal _).mp good)
    exact ⟨t,p,(legal _).mpr q,c,s⟩
  obtain ⟨T,tg,surj,inj,un,satisfied,rad,adj⟩ :=
    actual_matching defn start ext ((legal _).mpr initial)
  obtain ⟨U,u,read⟩ := actual_tree_action ih iinj tg surj inj
    (fun _ _ v => (ts _ _).mp (rad _ _ v))
    (fun _ _ _ _ v v' => (es _ _).symm.trans ((adj _ _ _ _ v v').trans (es _ _)))
  exact ⟨Tags,Edges,T,U,u,ts,es,un,fun _ _ v => (ts _ _).mp (rad _ _ v),satisfied,read⟩

/-- Every match whose encoded rank is real must occur in the exact
    physical slot map. Unused numerical labels impose no requirement. -/
def Completes (a I U : M.obj) (w : N M) :=
  ∀ p q : N M, Meets w p q → ∀ r, M.mem r a → IU4102.val I r (lo p).v →
    IU4102.rel U r (hi p).v (hi q).v

theorem completes_mono {a I U : M.obj} {p q : N M} (h : Pre p q)
    (v : Completes a I U q) : Completes a I U p :=
  fun i j e r ra ri => v i j (meets_mono h e) r ra ri

private theorem rel_code {G j x y : Γ → M.obj}
    (dg : V A G) (dj : V A j) (dx : V A x) (dy : V A y) :
    D A (fun p => IU4102.rel (G p) (j p) (x p) (y p)) := by
  apply D.ex
  let F := V.last A
  exact ((((dj.up.ord F).mem dg.up).congr (fun _ => (val_iff _ _ _).symm))).and
    (((dx.up.ord dy.up).mem F).congr (fun _ => (val_iff _ _ _).symm))

theorem completes_code {a I U : Γ → M.obj} (da : V A a) (dI : V A I) (dU : V A U)
    {w : Γ → N M} (dw : Num A w) : D A (fun p => Completes (a p) (I p) (U p) (w p)) := by
  apply D.allN
  apply D.allN
  let p := (Num.norm (V.last A)).up
  let q := Num.norm (V.last A.up)
  apply D.imp (meets_code dw.up.up p q)
  apply D.all
  let r := V.last A.up.up
  apply D.imp (r.mem da.up.up.up)
  apply D.imp
    (((r.ord p.up.lo.v).mem dI.up.up.up).congr (fun _ => (val_iff _ _ _).symm))
  exact rel_code dU.up.up.up r p.up.hi.v q.up.hi.v

def Certifies (a L W I X B Tests Banks x : M.obj) (j w : N M) :=
  ∃ u : N M, pairVal Tests j u ∧
    ∀ U, M.mem U Banks → Completes a I U w → ∀ y, M.mem y X →
      MovedDiagram M.omega a L W U x y → IU4102.row B u.v y

private theorem moved_code {a L W U x y : Γ → M.obj}
    (da : V A a) (dL : V A L) (dW : V A W) (dU : V A U) (dx : V A x) (dy : V A y) :
    D A (fun t => MovedDiagram M.omega (a t) (L t) (W t) (U t) (x t) (y t)) := by
  let s := fun n => match n with
    | 0 => fun _ => M.omega
    | 1 => a
    | 2 => L
    | 3 => W
    | 4 => U
    | 5 => x
    | _ + 6 => y
  have h (n : Nat) : V A (s n) := by
    rcases n with _|_|_|_|_|_|n
    · exact V.const _
    · exact da
    · exact dL
    · exact dW
    · exact dU
    · exact dx
    · exact dy
  exact (IU4101RawCoordinates.of_formula (movedDiagramF 0 1 2 3 4 5 6) h).congr
    (fun t => movedDiagramS (fun n => s n t) 0 1 2 3 4 5 6)

private theorem row_code {B k x : Γ → M.obj} (dB : V A B) (dk : V A k) (dx : V A x) :
    D A (fun t => IU4102.row (B t) (k t) (x t)) := by
  apply D.ex
  let y := V.last A
  exact (((dk.up.ord y).mem dB.up).congr (fun _ => (val_iff _ _ _).symm)).and (dx.up.mem y)

theorem certifies_code (a L W I X B Tests Banks x : M.obj) :
    Definable (Certifies a L W I X B Tests Banks x) := by
  intro δ G n s dn ds
  unfold Certifies
  apply D.exN
  let v := Num.norm (V.last G)
  apply D.and (val_code (V.const Tests) dn.up v)
  apply D.all
  let U := V.last G.up
  apply D.imp (U.mem (V.const Banks))
  apply D.imp (completes_code (V.const a) (V.const I) U ds.up.up)
  apply D.all
  let y := V.last G.up.up
  apply D.imp (y.mem (V.const X))
  exact (moved_code (V.const a) (V.const L) (V.const W) U.up (V.const x) y).imp
    (row_code (V.const B) v.up.up.v y)

theorem certifies_mono {a L W I X B Tests Banks x : M.obj} {n u v : N M} (pre : Pre u v) :
    Certifies a L W I X B Tests Banks x n u → Certifies a L W I X B Tests Banks x n v := by
  rintro ⟨c,cert,h⟩
  exact ⟨c,cert,fun U Ubank ext y yX mv => h U Ubank (completes_mono pre ext) y yX mv⟩

def Shape (a L W I : M.obj) (w : N M) :=
  IU4101SingleMatching.Consistent w ∧ (∀ k l, Meets w k l → SameRank k l) ∧
    ∀ k l u v, Meets w k l → Meets w u v → (Parent a L W I k u ↔ Parent a L W I l v)

/-- Finish an actual single-orbit construction from the printed
    finite-cylinder extension. The raw output is in the exact D and
    shares the whole prefix-equivalence class with the fixed input;
    this is not the Borel all-input recoding theorem. -/
theorem orbit_hits_core {a L W I C E Q P A G K Z X V F R Y q O B D x : M.obj}
    (H : IU4102.ZF M.obj) (hw : IU4102.omega M.omega) (ha : IU4102.ord a)
    (lad : IU4102.ladder M.omega a L) (tw : IU4102.tower M.omega a L C E Q)
    (data : FixedDiagram M.omega a L C E Q W P A G K Z X V F R Y q O)
    (ih : IU4102.graph I (IU4102.el a) (IU4102.el M.omega))
    (iinj : ∀ i j k, IU4102.val I i k → IU4102.val I j k → i = j)
    (core : IU4101.Core M.omega X B D)
    (meetB : ∀ u v : N M, ∀ x, IU4102.row B (IU4101FiniteBasis.joinWord u v).v x ↔
      IU4102.row B u.v x ∧ IU4102.row B v.v x)
    (hx : M.mem x X) (start : N M) (beg : Shape a L W I start)
    (extensions : ∀ Banks U Tests,
      (∀ f, M.mem f Banks ↔ TreeAction M.omega a L W f) →
      (∀ n w : N M, pairVal Tests n w ↔ Hit B U n w) →
      (∀ n w : N M, (∃ x, IU4102.row B w.v x) → ∃ v : N M,
        pairVal Tests n v ∧ (∃ x, IU4102.row B v.v x) ∧
          ∀ x, IU4102.row B v.v x → IU4102.row B w.v x) →
      ∀ i w, Shape a L W I w → ∃ t, Pre w t ∧ Shape a L W I t ∧
        Cover t i ∧ Certifies a L W I X B Tests Banks x i t) :
    ∃ U y, TreeAction M.omega a L W U ∧ M.mem y D ∧
      MovedDiagram M.omega a L W U x y ∧ IU4102.meet R a x y := by
  obtain ⟨Banks,bank⟩ := bankSpace H M.omega a L W
  obtain ⟨U,Tests,mt,test,density,hD⟩ := actual_core_certificates core meetB
  let cert := Certifies a L W I X B Tests Banks x
  have code : Definable cert := certifies_code a L W I X B Tests Banks x
  obtain ⟨Tg,Eg,T,S,action,tg,eg,union,same,certs,read⟩ :=
    matching_tree_action ih iinj code start beg (extensions Banks U Tests bank test density)
  obtain ⟨r,gr,_,_,eq,cluster⟩ := data.reindex H hw ha lad tw action
  obtain ⟨y,xy⟩ := IU4103.total gr hx
  have yX := (IU4103.typed gr xy).2
  have moved := ((eq x y).mp xy).2
  refine ⟨S,y,action,(hD y).mpr ⟨yX,?_⟩,moved,cluster x y xy⟩
  intro n
  let s := chain Tg Eg Eg cert start (IU823FO.S n)
  have ex : Completes a I S s := by
    intro p q pq i ia iv
    have tr := (union _ _).mpr ⟨n,pq⟩
    have id : idx I i = lo p := by
      unfold idx
      rw [read_old ih iv,asN_v]
    have p' : cp (idx I i) (hi p) = p :=
      (congrArg (fun j => cp j (hi p)) id).trans (IU4101DenseMixed.pair_split p)
    have q' : cp (idx I i) (hi q) = q := by
      have good := same _ _ tr
      exact (congrArg (fun j => cp j (hi q)) (id.trans good)).trans (IU4101DenseMixed.pair_split q)
    exact (read _ ia _ _).mpr (p'.symm ▸ q'.symm ▸ tr)
  obtain ⟨c,term,hit⟩ := certs n
  exact ⟨c,term,hit _ ((bank _).mpr action) ex _ yX moved⟩

end IU4101SingleTreeDock
