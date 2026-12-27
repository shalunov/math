import I8111Fibres

/-! One internal letter holds the entire compatible column of histories up to this turn. All letters range in a single bounded set. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Tower
universe u
variable {M : Model.{u}}
open Classical Internal
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T T₀ T₁ : Tree M} {r : Prop} {K : M.obj} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}

variable {R S₀ S₁ : Γ → Tree M} {ι : Γ → N M}
variable {E Z : M.obj}

variable {Φ : N M → M.obj → Prop} {π : N M → M.obj → M.obj}


def poolNodes (A : M.obj) := M.sUnion (image M M.omega (fun x => (stage A (asN M x)).nodes))
def letters (A : M.obj) := box M M.omega (poolNodes (M:=M) A)
def shorten (M : Model.{u}) (b : M.obj) (n : N M) := rows M (fun i => cut (atRow b i) n)
def write (M : Model.{u}) (b : M.obj) (X : M.obj) :=
  draw M X (fun t => shorten M b (S (asN M t)))

theorem shrinkD (a : V C u) (t : Num C i) : V C (fun j => shorten M (u j) (i j)) :=
  drawD (F:=fun j x => cut (atRow (u j) (asN M x)) (i j)) (V.const _)
    (cutD (a.up.rd (Num.norm (V.last _)).v) t.up)
theorem writeD (a : V C u) (b : V C v) : V C (fun j => write M (u j) (v j)) :=
  drawD (F:=fun j x => shorten M (u j) (S (asN M x))) b (shrinkD a.up (Num.norm (V.last _)).s)

theorem shorten_spec (M : Model.{u}) (b : M.obj) (n : N M) :
    ExactSeq M (shorten M b n) ∧ ∀ i : N M, atRow (shorten M b n) i = cut (atRow b i) n :=
  let e := rows_spec (F:=fun i => cut (atRow b i) n)
    (cutD (atD b (Num.norm (V.root M))) (Num.const _))
  ⟨(exact_sequence _ _).mp e.1,e.2⟩

theorem write_get (b : M.obj) (t : M.mem n.v X) :
    read M (write M b X) n.v = shorten M b (S n) := by
  rw [write,(draw_spec X (shrinkD (V.const b) (Num.norm (V.root M)).s)).get t,asN_v]

theorem Nodes.bound (v : Nodes A n b) : M.mem b (letters (M:=M) A) := by
  have map : Maps M M.omega (poolNodes A) b := by
    refine ⟨(exact_sequence _ _).mpr v.1,fun x h => ?_⟩
    let i : N M := ⟨x,h⟩
    have j : M.mem (stage A i).nodes (image M M.omega (fun t => (stage A (asN M t)).nodes)) :=
      (image_iff _ (stageD A (Num.norm (V.root M))).nodes _).mpr ⟨_,i.ok,by rw [asN_v]⟩
    exact (M.union_spec _ _).mpr ⟨_,j,(v.2 i).1.1⟩
  exact map.bound (fun _ t => t)

theorem Nodes.shorten (v : Nodes A n b) (d : System T k E A) (l : m ≤ n) :
    Nodes A m (Tower.shorten M b m) := by
  have e := shorten_spec M b m
  refine ⟨e.1,fun i => ?_⟩
  have g := (v.2 i).1
  have t := (v.2 (S i)).1
  have h : m ≤ depth (stage A i) (atRow b i) := by rwa [g.2]
  rw [Along,e.2,e.2]
  refine ⟨⟨(stage A i).closed _ g.1 _ h,dcut g.1 h⟩,?_⟩
  exact ((d.projection i).initial _ t.1 _ (by rwa [t.2])).symm.trans
    (congrArg (fun z => cut z m) (v.2 i).2)

theorem Nodes.write (v : Nodes A n b) (d : System T k E A) :
    Maps M n.v (letters (M:=M) A) (Tower.write M b n.v) := by
  apply (draw_spec _ (shrinkD (V.const b) (Num.norm (V.root M)).s)).maps
  intro x t
  let i : N M := ⟨x,down n _ t⟩
  rw [show asN M x = i from asN_v i]
  exact (v.shorten d (Sle.mpr (show i < n from t))).bound

theorem Nodes.truncate (v : Nodes A n b) (d : System T k E A) (l : m ≤ n) :
    cut (Tower.write M b n.v) m = Tower.write M (Tower.shorten M b m) m.v := by
  apply ((v.write d).clip (sub_of_le l)).extN ((v.shorten d l).write d)
  intro i t
  rw [clip_get _ t,write_get _ (tll t l),write_get _ t]
  apply seq_ext (shorten_spec _ _ _).1 (shorten_spec _ _ _).1
  intro j
  rw [(shorten_spec _ _ _).2,(shorten_spec _ _ _).2,(shorten_spec _ _ _).2]
  have u := (v.2 j).1
  exact ((finite_node (T:=stage A j) u.1).cut_cut (sub_of_le (by rwa [u.2])) (Sle.mpr t)).symm

end IU8111DC.TreeGame.Challenge.Tower
