import IU8111Equality
/-! Internal dependent choice gives all the sequence selection used
in the proof, even without determinacy. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace IU8111
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {t v : Γ → Fn M}


def SequenceIn (M : Model.{u}) (G X : M.obj) :=
  (∀ z, M.mem z G ↔ ∃ n : N M, z = M.ordered n.v (read M G n.v)) ∧
  ∀ n : N M, M.mem (read M G n.v) X

/-- Dependent choice for any serial relation restricted to X,
starting at any prescribed point, with a model-internal sequence. -/
def DC (M : Model.{u}) :=
  ∀ X R : M.obj, (∀ x, M.mem x X → ∃ y, M.mem y X ∧ M.atPair R x y) →
    ∀ x, M.mem x X → ∃ G, SequenceIn M G X ∧ read M G (0 : N M).v = x ∧
      ∀ n : N M, M.atPair R (read M G n.v) (read M G (S n).v)

def Nodes (M : Model.{u}) (P : N M → Fn M → Prop) (z : M.obj) :=
  ∃ i : N M, ∃ g : M.obj, z = M.ordered i.v g ∧ Graph (val M g) g ∧ P i (val M g)

theorem nodes_set {P : N M → Fn M → Prop} (d : DefRel M P) :
    ∃ X : M.obj, ∀ z, M.mem z X ↔ Nodes M P z := by
  let B := M.power (M.power (M.power M.omega))
  let T := M.sUnion (M.pair M.omega B)
  have defn : D (base M) (Nodes M P) := by
    apply D.exN; apply D.ex
    let n := (Num.norm (V.last (base M))).up
    let g := V.last (base M).up
    exact ((V.root M).up.up.eq (n.v.ord g)).and
      ((D.graph (FnV.rd g) g).and (d n (FnV.rd g)))
  obtain ⟨X,e⟩ := sep (M.power (M.power T)) defn
  refine ⟨X,fun z => (e z).trans ⟨And.right,fun t => ⟨?_,t⟩⟩⟩
  obtain ⟨i,g,rfl,h,_⟩ := t
  exact pair_bound ((M.union_spec _ _).mpr
    ⟨M.omega,(M.pair_spec _ _ _).mpr (.inl rfl),i.ok⟩)
    ((M.union_spec _ _).mpr ⟨B,(M.pair_spec _ _ _).mpr (.inr rfl),graph_bound h⟩)

def Steps (M : Model.{u}) (z : M.obj) :=
  ∃ i : N M, ∃ g h : M.obj, z = M.ordered (M.ordered i.v g) (M.ordered (S i).v h)

theorem dc_choice (dc : DC M) : SequenceChoice M := by
  intro P d e
  obtain ⟨X,x⟩ := nodes_set d
  have z (i : N M) : ∃ g, M.mem (M.ordered i.v g) X := by
    obtain ⟨f,inside,r⟩ := e i
    refine ⟨graphOf f,(x _).mpr ⟨i,_,rfl,?_⟩⟩
    rw [inside.graph.fun_eq]
    exact ⟨inside.graph,r⟩
  obtain ⟨R,v⟩ := sep (M.power (M.power X)) (p:=Steps M) (by unfold Steps; fd)
  have totalR : ∀ a, M.mem a X → ∃ y, M.mem y X ∧ M.atPair R a y := by
    intro a ha
    obtain ⟨i,g,rfl,_⟩ := (x a).mp ha
    obtain ⟨l,hl⟩ := z (S i)
    exact ⟨_,hl,(v _).mpr ⟨pair_bound ha hl,i,g,l,rfl⟩⟩
  obtain ⟨g,hg⟩ := z 0
  obtain ⟨G,hG,h0,r⟩ := dc X R totalR _ hg
  let node := fun n : N M => read M G n.v
  have numbered (i : N M) : ∃ b, node i = M.ordered i.v b := by
    apply D.ind (r:=fun j => ∃ b, node j = M.ordered j.v b) _ ⟨_,h0⟩ _ i
    · unfold node; fd
    rintro j ⟨l,hl⟩
    obtain ⟨t,f,a,w⟩ := ((v _).mp (r j)).2
    obtain ⟨w1,w2⟩ := op_inj (M:=M) w
    have eq := N.ext (op_inj (M:=M) (hl.symm.trans w1)).1
    exact ⟨a,by rw [← eq] at w2; exact w2⟩
  let dropIndex := fun i : N M => pick M.empty (fun b => node i = M.ordered i.v b)
  have u : V (base M) (fun z => dropIndex (asN M z)) := by
    apply V.pick (r:=fun y b => node (asN M y) = M.ordered (asN M y).v b) (V.const _)
    unfold node; fd
  obtain ⟨H,vh⟩ := seq_exists M (f:=dropIndex) u
  refine ⟨H,fun i => ?_⟩
  obtain ⟨b,hb⟩ := numbered i
  obtain ⟨j,c,hc,_,t⟩ := (x _).mp (hG.2 i)
  obtain ⟨e1,e2⟩ := op_inj (M:=M) (hb.symm.trans hc)
  have readB : dropIndex i = b :=
    pick_spec (p:=fun y => node i = M.ordered i.v y) hb
      (fun _ a => (op_inj (M:=M) (a.symm.trans hb)).2)
  rw [IU821FO.row,vh,readB,e2,N.ext e1]
  exact t

theorem cone_upper_dc (M : Model.{u}) (dc : DC M) (F : M.obj) :
    ∃ c : Real M, ∀ b, TLe c b → ∀ k a, Delta M F k a → Sb M F b k a :=
  upper_cut (dc_choice dc) F

theorem cone_content_dc_of_decided (M : Model.{u}) (dc : DC M) (F : M.obj)
    (game : ∀ k a, Decided M F k a) : Equality M F :=
  cone_content_of_decided (dc_choice dc) F game

end IU8111
