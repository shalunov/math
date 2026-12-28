import TreeFixHull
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

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

def Predense (W : Stock V) (B a : V.obj) :=
  ∀ {G : Set V.obj}, ∀ z : Generic (first V) G, a ∈ G →
    ∀ x, (successor W z).valid x →
      ∃ y, (Ext z).mem y ((emb z).j B) ∧ Cross.Bound (successor W z) x y

structure Result (W : Stock V) (A U f F B : V.obj) : Prop where
  old : V.mem B A
  fixed : V.app f B = B
  internal : V.mem B U
  carrier : V.sub B W.Q
  count : Count V B
  labels : ∃ a, V.mem a F ∧ Fixed V a B ∧ ¬ Cross.Failure W a B
  wide : Predense W B (V.sUnion F)

structure Ready (W : Stock V) (H A U f N : V.obj) (forms : List Formula) : Prop where
  data : Prepared W H A U f forms
  library : Library W H A
  app : missing ∈ forms
  name : EdgeName W N
  old : V.mem N A
  graph : ∃ X, V.mem X A ∧ V.Product W.Q W.Q X

structure Stage (W : Stock V) (H A U f N p F g R v : V.obj) (forms : List Formula) : Prop where
  hull : ChosenHull W H A U f p F g forms
  read : Reads V A U f F R v
  edge : Edges V (V.app f (C V)) (V.app f W.Q) (V.sUnion F) (V.app v (V.app f N))
  names : ∀ n, V.mem n U →
    Maximal V (V.app f W.Q) (V.app v (V.app f N)) (V.app v n) →
    Result W A U f F (V.app v n)

theorem realize (i : Ready W H A U f N forms) (h : ChosenHull W H A U f p F g forms)
    (r : Reads V A U f F R v) : Stage W H A U f N p F g R v forms := by
  have a : Atomic W H A U f p F g forms := ⟨h,i.library.atom⟩
  obtain ⟨X,b,j⟩ := i.graph
  have l := a.edge_value r.eval i.library.ground i.old b j i.name
  refine ⟨h,r,l,?_⟩
  intro n e m
  obtain ⟨x,t,rfl⟩ := i.data.candidate.slice.d.maps.2 n e
  obtain ⟨Y,y,s⟩ := translate a i.library i.app r.eval t m.1
  obtain ⟨o₀,o,c,w,k,z⟩ := h.determined y s l m
  exact ⟨o₀,o,c,w,k,z,fun g q => h.predense y s l m g q⟩

theorem Ready.run (i : Ready W H A U f N forms) (m : V.mem p A) (v : Valid V p) :
    ∃ F g R w, Stage W H A U f N p F g R w forms := by
  obtain ⟨_,_,_,_,h,r⟩ := chosen i.data m v
  exact ⟨_,_,_,_,realize i h r⟩

theorem before_generic (W : Stock V) (name : EdgeName W N)
    (forms : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A U f, Universe V k χ H ∧ Ready W H A U f N (missing :: forms) ∧
      V.sub S A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∀ p, V.mem p A → Valid V p →
        ∃ F g R w, Stage W H A U f N p F g R w (missing :: forms) := by
  obtain ⟨X,x⟩ := V.cartesian W.Q W.Q
  obtain ⟨_,_,_,_,_,_,h,d,l,_,s,t⟩ :=
    prepare_over W (missing :: forms) (X :: N :: params) c (fun _ _ => True)
      (fun _ _ _ _ _ => Enough.base (fun _ _ => trivial))
  have r : Ready W _ _ _ _ N (missing :: forms) :=
    ⟨d,l,List.mem_cons_self ..,name,t N (by simp),_,t X (by simp),x⟩
  exact ⟨_,_,_,_,_,_,h,r,s,fun _ u => t _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ u)),
    fun _ m v => r.run m v⟩

end IU13B2.Dyadic.InternalTree
