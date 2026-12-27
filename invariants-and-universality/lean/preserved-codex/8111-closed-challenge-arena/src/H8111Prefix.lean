import G8111Client

/-! Finite prefixes inside the original tree. Residual nodes retain the shared prefix. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4900
variable {Γ : Type u} {C : Ctx M Γ}
variable {a b c d : Γ → M.obj} {i j : Γ → N M}
variable {T : Tree M} {A B X Y Z U R Q H f g h p s x y z : M.obj} {n m k l : N M}


def Below (T : Tree M) (f g : M.obj) :=
  depth T f ≤ depth T g ∧ cut g (depth T f) = f

def Comparable (T : Tree M) (f g : M.obj) := Below T f g ∨ Below T g f

theorem belowD (T : Tree M) (v : V C a) (w : V C b) :
    D C (fun t => Below T (a t) (b t)) :=
  ((depthD T v).le (depthD T w)).and ((cutD w (depthD T v)).eq v)

theorem compD (T : Tree M) (v : V C a) (w : V C b) :
    D C (fun t => Comparable T (a t) (b t)) :=
  (belowD T v w).or (belowD T w v)

theorem dcut (v : M.mem f T.nodes) (e : n ≤ depth T f) :
    depth T (cut f n) = n :=
  ((finite_node (T:=T) v).clip (sub_of_le e)).length

theorem cut_zero (M : Model.{u}) (f : M.obj) : cut f (0 : N M) = M.empty := by
  have a := draw_spec (0 : N M).v ((V.const f).rd (V.root M))
  apply M.ext
  intro t
  exact ⟨fun e => by obtain ⟨_,b,_⟩ := (a t).mp e; exact (M.empty_spec _ b).elim,fun e => (M.empty_spec _ e).elim⟩

theorem bottom (T : Tree M) (f : M.obj) : Below T M.empty f := by
  have l : depth T M.empty = 0 := (root_map M T.alphabet).length
  rw [Below,l,cut_zero]
  exact ⟨zle _,rfl⟩

theorem initial (v : M.mem f T.nodes) (e : n ≤ depth T f) :
    Below T (cut f n) f := by
  rw [Below,dcut v e]
  exact ⟨e,rfl⟩

theorem same (v : M.mem f T.nodes) : Below T f f :=
  ⟨refl _,(finite_node (T:=T) v).cut_self⟩

theorem Below.transitive (a : Below T f g) (b : Below T g h) (v : M.mem h T.nodes) :
    Below T f h := by
  refine ⟨ll a.1 b.1,?_⟩
  rw [← (finite_node (T:=T) v).cut_cut (sub_of_le b.1) a.1,b.2,a.2]

theorem common (a : Below T f h) (b : Below T g h) (v : M.mem h T.nodes)
    (l : depth T f ≤ depth T g) : Below T f g := by
  have t := (finite_node (T:=T) v).cut_cut (sub_of_le b.1) l
  rw [b.2,a.2] at t
  exact ⟨l,t⟩

theorem linear (a : Below T f h) (b : Below T g h) (v : M.mem h T.nodes) :
    Comparable T f g :=
  (total _ _).elim (fun l => .inl (common a b v l))
    (fun l => .inr (common b a v (le_of_lt l)))

theorem child (v : M.mem f T.nodes) (e : M.mem x T.alphabet) :
    Below T f (snoc f (depth T f) x) := by
  have u := finite_node (T:=T) v
  exact ⟨by rw [show depth T (snoc f (depth T f) x) = _ from (u.snoc_map e).length]
            exact le_of_lt (next _), u.drop_snoc e⟩

def residual (T : Tree M) (R f : M.obj) :=
  Chart.part M R (Comparable T f)

theorem resD (T : Tree M) (v : V C a) (w : V C b) :
    V C (fun t => residual T (a t) (b t)) :=
  partD (P:=fun t => Comparable T (b t)) v (compD T w.up (V.last C))

theorem mem_res (T : Tree M) (R f g : M.obj) :
    M.mem g (residual T R f) ↔ M.mem g R ∧ Comparable T f g :=
  Chart.part_spec (compD T (V.const f) (V.root M)) g

theorem res_sub (T : Tree M) (R f : M.obj) : M.sub (residual T R f) R :=
  fun _ t => ((mem_res _ _ _ _).mp t).1

theorem res_root (T : Tree M) (R : M.obj) : residual T R M.empty = R :=
  M.ext _ _ fun f => (mem_res _ _ _ _).trans
    ⟨And.left,fun a => ⟨a,.inl (bottom T f)⟩⟩

theorem res_nested (s : M.sub R T.nodes) (v : M.mem g T.nodes) (d : Below T f g) :
    residual T (residual T R f) g = residual T R g := by
  apply M.ext; intro h
  rw [mem_res,mem_res,mem_res]
  constructor
  · exact fun t => ⟨t.1.1,t.2⟩
  rintro ⟨e,t⟩
  refine ⟨⟨e,?_⟩,t⟩
  exact t.elim (fun a => .inl (d.transitive a (s _ e))) (fun a => linear d a v)

end IU8111DC.TreeGame.Challenge
