import TreePathSets
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment

theorem fixed_history {forms : List Formula} (d : Collapse V H A U g forms)
    (v : StemCode.ValidStems W S) (h : Search V S a f B₀ T E)
    (w : Trie V T E Y L) (m : V.mem z Y) (b : V.mem z A) : V.app g z = z := by
  obtain ⟨n,u,rfl,q,k,_⟩ := (w.nodes _).mp m
  have l := V.laws.infinity.1.2 _ q
  have j := (d.unpack b).2
  rw [d.ordered b,d.digit q]
  refine congrArg (V.ordered n) (d.fixed j (count_map k (sub_bound (small l))) ?_)
  intro i p e
  obtain ⟨_,a,rfl⟩ := k.1 _ p
  rw [d.ordered e,d.digit (small l _ a),fixed_node d v ((h.nodes _).mp (k.2 _ a).1)
    (d.unpack e).2]

theorem fixed_paths {forms : List Formula} (d : Collapse V H A U g forms)
    (v : StemCode.ValidStems W S) (h : Search V S a f B₀ T E)
    (w : Trie V T E Y L) (n : Count V Y) (k : Count V L) (y : V.mem Y A) (l : V.mem L A) :
    V.app g Y = Y ∧ V.app g L = L := by
  refine ⟨d.fixed y n (fun _ => fixed_history d v h w),d.fixed l k ?_⟩
  intro j p b
  obtain ⟨_,_,x,u,rfl⟩ := w.edges.1 _ p
  rw [d.ordered b,fixed_history d v h w x (d.unpack b).1,fixed_history d v h w u (d.unpack b).2]

structure PathTransfer (W : Stock V) (U X Q S a f B₀ T E Y L : V.obj) : Prop where
  raw : Transfer W U X Q S a f B₀ T E
  trie : Trie V T E Y L
  nodes : V.mem Y U
  links : V.mem L U
  size : Count V Y ∧ Count V L
  digits : ∃ j Z c, Numbering V Y L j Z c
  large : Cross.Failure W a B₀ ↔ ∃ b, Branch V Y L b
  small : Slice.FailureIn V U V.omega X Q a B₀ ↔ ∃ b, V.mem b U ∧ Branch V Y L b
  certificate : (¬ Slice.FailureIn V U V.omega X Q a B₀) ↔
    ∃ R r, V.mem R U ∧ V.mem r U ∧ Rank V Y L R r

theorem exact_tree (h : Settled W U X Q S a f B₀) (o : PathOps V U) :
    ∃ T E Y L, PathTransfer W U X Q S a f B₀ T E Y L := by
  obtain ⟨T,E,r⟩ := transfer h
  obtain ⟨_,_,t,c,_⟩ := search a f B₀ h.stems
  obtain ⟨rfl,rfl⟩ := search_ext r.code.toSearch t
  obtain ⟨Y,L,y,l,w,n,k⟩ := paths o r.code.states r.code.edges c
  have g := r.large.trans (branches w)
  have b := r.reflected.symm.trans (g.trans (reflect_branch h.ops.toBasis y l))
  refine ⟨_,_,_,_,r,w,y,l,⟨n,k⟩,number L n,g,b,?_⟩
  rw [b]
  exact ⟨local_rank h.ops.toBasis y l,fun ⟨_,_,_,_,p⟩ ⟨_,_,q⟩ => excludes p q⟩

end IU13B2.Dyadic.InternalTree
