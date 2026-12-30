import SharpActualEMReceiverTable
import SharpActualEMTicketFrameDef
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
open IU16410 IU16410.ZFCModel
open IU13B2.Dyadic.InternalTree.Loom renaming
  emCompiler_sharpFormulaNodes → sharpFormulaNodes,
  emCompiler_sharpFormulaReads → sharpFormulaReads,
  emCompiler_sharpProgramCode → sharpProgramCode,
  emCompiler_sharp_compile_ordinary_formula → sharp_compile_ordinary_formula,
  emCompiler_sharp_formula_node_children → sharp_formula_node_children,
  emCompiler_sharp_formula_node_root → sharp_formula_node_root,
  emCompiler_sharp_program_atom_read → sharp_program_atom_read,
  emCompiler_sharp_program_child_read → sharp_program_child_read,
  emCompiler_sharp_rel_bound_cross → sharp_rel_bound_cross,
  emCompiler_sharp_tag_natural → sharp_tag_natural

namespace IU13B2.Dyadic.InternalTree.Loom

/-- Compile before choosing the marked level. The induction on program
nodes is adapted from SharpOrdinaryTarski. Both levels use the same edge
table, rank table and root, even if the level frames were built separately. -/
theorem sharp_actual_em_uniform_ordinary_row (V : ZFCModel.{0}) (start : Nat) (f : Formula) :
    ∃ z, ∀ A U C E S, sharpEMTicketFrame V A U C E S → V.mem z C ∧
      ∀ g, V.Map g V.omega U →
        (V.atPair S z g ↔ sharpClassSat V.mem (fun x => V.mem x U) (sharpExternalEnv V g) f) := by
  obtain ⟨P,prod⟩ := V.cartesian V.omega V.omega
  obtain ⟨e,k,em,km,gr,rk,rd⟩ := sharp_compile_ordinary_formula prod start f
  let c := sharpProgramCode V e k
  refine ⟨c start,?_⟩
  rintro Par U _ _ _ ⟨G,P',syn,full,rfl,rfl,rfl⟩
  have eq : P = P' := V.laws.ext _ _ fun x => (prod x).trans (syn.1 x).symm
  subst P'
  have hc (i : Nat) : V.mem (c i) G.C := (syn.2.1 _).mpr
    ⟨e,k,_,em,km,sharp_tag_natural V i,rfl,rk,gr⟩
  obtain ⟨_,_,el,er,ml,mr,mk,fl,fr,bdy⟩ := syn
  have reads (i : Nat) (p : Formula) (ip : (i,p) ∈ sharpFormulaNodes start f)
      (t : Nat) (T : V.obj) (r : V.Rel G.C V.omega T (sharpRootRead V (sharpTag V t)))
      (j : V.obj) :
      V.atPair T (c i) j ↔ ∃ n, (t,i,n) ∈ sharpFormulaReads i p ∧ j = sharpTag V n :=
    sharp_program_atom_read V i t p (rd i p ip) (hc i) r j
  have kids (i : Nat) (p : Formula) (ip : (i,p) ∈ sharpFormulaNodes start f)
      (t : Nat) (T : V.obj) (r : V.Rel G.C G.C T (sharpChildRead V (sharpTag V t)))
      (j : V.obj) :
      V.atPair T (c i) j ↔ ∃ n, (t,i,n) ∈ sharpFormulaReads i p ∧ j = c n := by
    exact (sharp_program_child_read V i t p (rd i p ip) (hc i) r j).trans
      ⟨fun ⟨n,h,e,_⟩ => ⟨n,h,e⟩,fun ⟨n,h,e⟩ => ⟨n,h,e,e ▸ hc n⟩⟩
  let d (i : Nat) (g : V.obj) := V.ordered (c i) g
  have hd (i : Nat) (g : V.obj) (hg : V.mem g G.E) : V.mem (d i g) G.D :=
    (G.nodes _).mpr ⟨_,_,hc i,hg,rfl⟩
  have ar (i : Nat) (g : V.obj) :
      V.mem (d i g) G.A ↔
        V.mem (d i g) G.D ∧ sharpAtomic V G.EL G.ER G.ML G.MR G.Mk Par (c i) g := by
    rw [G.atomic]
    constructor
    · rintro ⟨h,c',g',eq,a⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨h,a⟩
    · exact fun ⟨h,a⟩ => ⟨h,_,_,rfl,a⟩
  have qr (i : Nat) (g : V.obj) :
      V.mem (d i g) G.Q ↔ V.mem (d i g) G.D ∧ ∃ z, V.atPair G.Bdy (c i) z := by
    rw [G.quant]
    constructor
    · rintro ⟨h,c',g',z,eq,a⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨h,z,a⟩
    · exact fun ⟨h,z,a⟩ => ⟨h,_,_,z,rfl,a⟩
  have lr (i : Nat) (g j : V.obj) (hg : V.mem g G.E) :
      V.atPair G.L (d i g) j ↔ ∃ z, j = V.ordered z g ∧ V.atPair G.Fl (c i) z := by
    constructor
    · intro h
      obtain ⟨c',z,g',eq,jz,p⟩ := (G.left.2 _ _ (hd i g hg)
        (sharp_rel_bound_cross G.left h).2).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨z,jz,p⟩
    · rintro ⟨z,rfl,p⟩
      have hz := (sharp_rel_bound_cross fl p).2
      exact (G.left.2 _ _ (hd i g hg) ((G.nodes _).mpr ⟨_,_,hz,hg,rfl⟩)).mpr
        ⟨_,_,_,rfl,rfl,p⟩
  have rr (i : Nat) (g j : V.obj) (hg : V.mem g G.E) :
      V.atPair G.R (d i g) j ↔ ∃ z, j = V.ordered z g ∧ V.atPair G.Fr (c i) z := by
    constructor
    · intro h
      obtain ⟨c',z,g',eq,jz,p⟩ := (G.right.2 _ _ (hd i g hg)
        (sharp_rel_bound_cross G.right h).2).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨z,jz,p⟩
    · rintro ⟨z,rfl,p⟩
      have hz := (sharp_rel_bound_cross fr p).2
      exact (G.right.2 _ _ (hd i g hg) ((G.nodes _).mpr ⟨_,_,hz,hg,rfl⟩)).mpr
        ⟨_,_,_,rfl,rfl,p⟩
  have br (i : Nat) (g j : V.obj) (hg : V.mem g G.E) :
      V.atPair G.H (d i g) j ↔ ∃ z b x, j = V.ordered z b ∧ V.atPair G.Bdy (c i) z ∧
        V.mem b G.E ∧ V.mem x U ∧ sharpAssignmentPush V g b x := by
    constructor
    · intro h
      have hj := (G.children _ _ (hd i g hg) (.inr (.inr h))).1
      obtain ⟨c',z,g',b,x,eq,je,zp,xU,px⟩ := (G.body _ _ (hd i g hg) hj).mp h
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      obtain ⟨z',b',_,be,eq'⟩ := (G.nodes _).mp hj
      have beq := (ordered_inj (M := V) (je.symm.trans eq')).2
      exact ⟨z,b,x,je,zp,beq.symm ▸ be,xU,px⟩
    · rintro ⟨z,b,x,rfl,zp,be,xU,px⟩
      have hz := (sharp_rel_bound_cross bdy zp).2
      exact (G.body _ _ (hd i g hg) ((G.nodes _).mpr ⟨_,_,hz,be,rfl⟩)).mpr
        ⟨_,_,_,_,_,rfl,rfl,zp,xU,px⟩
  have truth (p : Formula) (i : Nat) (ip : (i,p) ∈ sharpFormulaNodes start f)
      (g : V.obj) (hg : V.mem g G.E) :
      V.mem (d i g) G.S ↔ sharpClassSat V.mem (fun x => V.mem x U) (sharpExternalEnv V g) p := by
    induction p generalizing i g
    all_goals
      have E (j) := reads i _ ip 0 _ el j
      have F (j) := reads i _ ip 1 _ er j
      have M (j) := reads i _ ip 2 _ ml j
      have N (j) := reads i _ ip 3 _ mr j
      have K (j) := reads i _ ip 4 _ mk j
      have L (j) := kids i _ ip 5 _ fl j
      have R (j) := kids i _ ip 6 _ fr j
      have B (j) := kids i _ ip 7 _ bdy j
      have dg := hd i g hg
      have mg := G.env _ hg
      rw [G.truth,and_iff_right dg]
      unfold sharpTruthStep
      rw [ar,and_iff_right dg,qr,and_iff_right dg]
      simp only [sharpAtomic,E,F,M,N,K,lr _ _ _ hg,rr _ _ _ hg,br _ _ _ hg,L,R,B]
    case eq a b =>
      simp [sharpFormulaReads,sharpClassSat,sharpExternalEnv]
      constructor
      · rintro ⟨x,l,r⟩
        exact (map_at mg l).trans (map_at mg r).symm
      · intro h
        exact ⟨_,(mg.2 _ (sharp_tag_natural V a)).2,h.symm ▸ (mg.2 _ (sharp_tag_natural V b)).2⟩
    case mem a b =>
      simp [sharpFormulaReads,sharpClassSat,sharpExternalEnv]
      constructor
      · rintro ⟨x,l,y,r,h⟩
        exact (map_at mg l).symm ▸ (map_at mg r).symm ▸ h
      · intro h
        exact ⟨_,(mg.2 _ (sharp_tag_natural V a)).2,_,(mg.2 _ (sharp_tag_natural V b)).2,h⟩
    case bot => simp [sharpFormulaReads,sharpClassSat]
    case imp a b ia ib =>
      simp [sharpFormulaReads,sharpClassSat]
      obtain ⟨aN,bN⟩ := (sharp_formula_node_children start f i (.imp a b) ip).1 a b rfl
      exact imp_congr (ia _ aN g hg) (ib _ bN g hg)
    case all p ih =>
      simp [sharpFormulaReads,sharpClassSat]
      have pN := (sharp_formula_node_children start f i (.all p) ip).2 p rfl
      constructor
      · intro h x xu
        obtain ⟨b,be,bp⟩ := G.closure g x hg xu
        have r := (ih _ pN b be).mp (h _ _ _ rfl rfl be _ xu bp)
        rwa [sharp_external_env_push V (G.env _ hg) (G.env _ be) bp] at r
      · intro h z j b ze eq be x xu bp
        subst z
        subst j
        apply (ih _ pN b be).mpr
        simpa only [sharp_external_env_push V (G.env _ hg) (G.env _ be) bp] using h x xu
  exact ⟨hc start,fun g gm =>
    truth f start (sharp_formula_node_root start f) g ((full g).mpr gm)⟩

variable {V : ZFCModel.{0}} {A U W C E S C' E' S' : V.obj}

/-- Arbitrary external assignments are allowed. Only the finite set of slots
inspected by the given ordinary formula is copied to an internal assignment. -/
theorem sharp_actual_em_pairwise_elementary (sub : V.sub U W)
    (f : sharpEMTicketFrame V A U C E S) (g : sharpEMTicketFrame V A W C' E' S')
    (h : ∀ c a, V.mem c C → V.Map a V.omega U → (V.atPair S c a ↔ V.atPair S' c a)) :
    classElementary V.mem (fun x => V.mem x U) (fun x => V.mem x W) := by
  refine ⟨sub,?_⟩
  intro s hs φ
  obtain ⟨c,read⟩ := sharp_actual_em_uniform_ordinary_row V 0 φ
  obtain ⟨cc,left⟩ := read _ _ _ _ _ f
  obtain ⟨_,right⟩ := read _ _ _ _ _ g
  obtain ⟨k,slots⟩ := sharp_actual_em_formula_slots V φ
  obtain ⟨a,m,v⟩ := sharp_actual_em_fill_slots k s hs
  have agree (X : V.obj) := slots X (sharpExternalEnv V a) s v
  exact (agree U).symm.trans ((left a m).symm.trans
    ((h c a cc m).trans ((right a (sharp_em_map_widen m sub)).trans (agree W))))

end IU13B2.Dyadic.InternalTree.Loom
