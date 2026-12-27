import N8111Cone

/-! Longer original histories need no further membership in W or Q. Every legal one-step extension projects back to that same child. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Negative
universe u
variable {M : Model.{u}}
open Classical Fixed
set_option maxHeartbeats 3000000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {B F G H J P Q R U W X a b f g h p s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


structure Extends (T : Tree M) (P : M.obj) (k : N M) (J : M.obj)
    (m : N M) (b g h : M.obj) : Prop where
  in_domain : M.mem h (cone T b)
  least_eq : first T P k h = first T P k g
  witness_eq : witness T P k h = witness T P k g
  answer_eq : M.ordered (read M h (reply k).v) (cert T (witness T P k h)) =
    M.ordered (read M g (reply k).v) (cert T (witness T P k g))
  same_cut : cut (read M J h) (finish k) = cut (read M J g) (finish k)
  lower : cut (read M J h) (depth T g) = read M J g
  bound : m ≤ depth T g

theorem Origin.extends_history (o : Origin c k s z a Q w f m b)
    (v : M.mem g (cone T b)) (u : M.mem h T.nodes) (l : Below T g h) :
    Extends T P k (lifts T k w b) m b g h := by
  have j := cone_up v u l
  have A := o.lookup v
  have D := o.lookup j
  refine ⟨j,D.index.trans A.index.symm,D.selected.trans A.selected.symm,?_,
    D.middle.trans A.middle.symm,o.coherent v u l,o.found.bound ((mem_cone _ _ _).mp v).2⟩
  rw [A.selected,D.selected,← D.reply_eq,← A.reply_eq]

theorem Origin.append (o : Origin c k s z a Q w f m b)
    (v : M.mem g (cone T b)) (j : OptionAt T g x) :
    let h := snoc g (depth T g) x
    let y := read M (lifts T k w b) g
    let attr := M.ordered x (residual T (cert T b) h)
    M.mem h (cone T b) ∧ M.mem attr (alphabet T) ∧
      read M (lifts T k w b) h = snoc y (depth T g) attr ∧
      M.mem (snoc y (depth T g) attr) (arena c k).nodes ∧
      read M (projectionGraph T P k) (snoc y (depth T g) attr) = h := by
  let h := snoc g (depth T g) x
  obtain ⟨u,r⟩ := (mem_cone _ _ _).mp v
  have t : Below T g h := Challenge.child u j.1
  have a := cone_up v j.2 t
  have d := o.lookup a
  have len : depth T h = S (depth T g) := ((finite_node (T:=T) u).snoc_map j.1).length
  have n : depth T g < depth T h := by rw [len]; exact next _
  have e := d.tail _ (ll o.long r.1) n
  have raw : read M h (depth T g).v = x := snoc_last _ _ _
  have self : cut h (S (depth T g)) = h := ((finite_node (T:=T) u).snoc_map j.1).cut_self
  change read M (read M (lifts T k w b) h) (depth T g).v =
    M.ordered (read M h (depth T g).v) (residual T (cert T b) (cut h (S (depth T g)))) at e
  rw [raw,self] at e
  have eq := d.run.1.split (sub_of_le (Sle.mpr n))
  have len' : cut (read M (lifts T k w b) h) (S (depth T g)) = read M (lifts T k w b) h := by
    rw [← len]
    exact d.run.1.cut_self
  rw [len',o.coherent v j.2 t,e] at eq
  refine ⟨a,pair_letter j.1 (fun _ p => res_sub T T.nodes b _ (res_sub _ _ _ _ p)),eq,?_⟩
  rw [← eq]
  exact ⟨d.legal,d.projects⟩

end IU8111DC.TreeGame.Challenge.Negative
