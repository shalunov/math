import B2InsideUnique
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

variable {I : V.obj → Prop} {p U W F Z G i j : V.obj}
variable {P Q : (Nat → V.obj) → Prop} {R : (Nat → V.obj) → V.obj → Prop}

theorem insideDef.cut (h : SharpActualInnerZF V I) (ip : I p) (d : insideDef V I p P)
    (ia : I a) (c : ∀ i, I (s i)) :
    ∃ Z, I Z ∧ ∀ z, V.mem z Z ↔ V.mem z a ∧ P (push z s) := by
  obtain ⟨φ,b⟩ := d
  obtain ⟨Z,l,t⟩ := h.sep _ ia _ (inner_push c ip) (sharpRename flipHead φ)
  exact ⟨Z,l,fun z => (t _).trans (and_congr_right fun u =>
    (flipHead.truth (V := V) _ _ _ _ _).trans (b _ (inner_push c (h.transitive _ _ ia u))))⟩

def frontThird := push 2 (push 0 (push 1 (fun i => i+3)))

theorem insideDef.image (h : SharpActualInnerZF V I) (ip : I p) (d : insideDef V I p P)
    (ia : I a) (c : ∀ i, I (s i)) (unique : ∀ x y z, V.mem x a → I y → I z →
      P (push y (push x s)) → P (push z (push x s)) → y = z) :
    ∃ Z, I Z ∧ ∀ z, V.mem z Z ↔ I z ∧ ∃ x, V.mem x a ∧ P (push z (push x s)) := by
  obtain ⟨φ,b⟩ := d
  have eq (x y) (u : V.mem x a) (w : I y) :
      sharpClassSat V.mem I (push y (push x (push p s))) (sharpRename frontThird φ) ↔
        P (push y (push x s)) := by
    have q : push y (push x (push p s)) ∘ frontThird = push p (push y (push x s)) := by
      funext i; rcases i with _|_|_|i <;> rfl
    rw [sharp_class_rename,q]
    exact b _ (inner_push (inner_push c (h.transitive _ _ ia u)) w)
  obtain ⟨Z,l,t⟩ := h.repl _ ia _ (inner_push c ip) (sharpRename frontThird φ)
    (fun x y z m v w u r => unique x y z m v w ((eq _ _ m v).mp u) ((eq _ _ m w).mp r))
  exact ⟨Z,l,fun z => (t _).trans (and_congr_right fun w =>
    exists_congr fun _ => and_congr_right fun m => eq _ _ m w)⟩

def priorStages (V : ZFCModel.{0}) (I : V.obj → Prop) (B a : V.obj) :=
  ∀ i, V.mem i a → ∃ y, I y ∧ insidePoint V I B i y

theorem insidePoint.graph (h : SharpActualInnerZF V I)
    (ip : I p) (e : stepExpressed V I p B) (o : V.Ordinal a) :
    ∃ G, I G ∧ ∀ i z, V.atPair G i z ↔ V.mem i a ∧ I z ∧ insidePoint V I B i z := by
  have d : insideDef V I p (fun s => ∃ y, I y ∧ insidePoint V I B (s 1) y ∧
      s 0 = V.ordered (s 1) y) := by
    apply insideDef.exists
    exact (insideDef.point h e 2 0).both (insideDef.ordered h p 1 2 0)
  obtain ⟨G,ig,q⟩ := d.image (s := V.env p) h ip (h.ordinals a o) (fun _ => ip) (by
    rintro i _ _ m _ _ ⟨y,_,u,eq⟩ ⟨z,_,v,eq'⟩
    exact eq.trans ((congrArg (V.ordered i) (u.unique (ord_mem o m) v)).trans eq'.symm))
  refine ⟨G,ig,?_⟩
  intro i z
  constructor
  · intro t
    obtain ⟨_,j,m,y,yI,l,eq⟩ := (q _).mp t
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) (x := i) (y := z) eq
    exact ⟨m,yI,l⟩
  rintro ⟨m,zI,l⟩
  exact (q _).mpr ⟨h.ordered (h.transitive _ _ (h.ordinals a o) m) zI,i,m,z,zI,l,rfl⟩

end IU13B2.Dyadic.InternalTree.Loom
