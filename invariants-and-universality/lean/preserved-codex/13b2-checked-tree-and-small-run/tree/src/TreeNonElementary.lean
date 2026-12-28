import TreeExact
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

theorem roster_index (r : FirstTrace.Roster V U X P) (m : V.mem a P) :
    ∃ f, V.mem f U ∧ Index V a f := by
  obtain ⟨B,⟨_,j,h,k,l⟩,o⟩ := ((r.entries _).mp m).2.2.2.1
  obtain ⟨A,_,_,g⟩ := asMap (r.ok m)
  have e : A = B := by
    apply V.laws.ext
    intro x
    rw [o]
    exact ⟨fun e => ⟨_,(g.2 x e).2⟩,fun ⟨_,y⟩ => (pair_domain g y).1⟩
  subst A
  exact ⟨j,h,B,g,k,l⟩

theorem same_candidate (o : PathOps V U) (r : FirstTrace.Roster V U X P)
    (v : StemCode.ValidStems W S) (j : V.mem S U) (q : Portion V U W.Q Q)
    (m : V.mem a P) (l : V.mem B₀ U) (e : V.sub B₀ Q) :
    ∃ f T E Y L, V.mem f U ∧ Index V a f ∧ PathTransfer W U X Q S a f B₀ T E Y L ∧
      (Cross.Failure W a B₀ ↔ Slice.FailureIn V U V.omega X Q a B₀) ∧
      ((¬ Slice.FailureIn V U V.omega X Q a B₀) → Predense W B₀ a) := by
  obtain ⟨f,b,i⟩ := roster_index r m
  have s : V.sub B₀ W.Q := fun _ x => ((q _).mp (e _ x)).2
  have t : Settled W U X Q S a f B₀ :=
    ⟨o.toOperations,r.space,r.points,q,v,j,((r.entries _).mp m).1,r.ok m,b,i,l,s⟩
  obtain ⟨_,_,_,_,p⟩ := exact_tree t o
  exact ⟨_,_,_,_,_,b,i,p,p.raw.reflected,fun n _ g h =>
    Cross.coverage g h s (mt p.raw.reflected.mp n)⟩

theorem same_regular (h : Universe V k χ H) (ω : V.mem V.omega H) (x : V.mem (C V) H)
    (q : V.mem W.Q H) (m : V.mem a H) (u : Valid V a) (s : V.sub B₀ W.Q) :
    ∃ S f T E Y L, StemCode.ValidStems W S ∧ Index V a f ∧
      PathTransfer W H (C V) W.Q S a f B₀ T E Y L := by
  obtain ⟨S,v⟩ := StemCode.valid_stems_exist W
  obtain ⟨j,A,b,c,i⟩ := indices u
  have y : V.mem A H :=
    h.subset x (fun _ n => (inputs u (b.2 _ n).2).1)
  have r := regular_paths h ω
  have e : Settled W H (C V) W.Q S a j B₀ :=
    ⟨r.toOperations,x,fun _ => ⟨fun l => ⟨h.transitive _ x _ l,l⟩,And.right⟩,
      fun _ => ⟨fun l => ⟨h.transitive _ q _ l,l⟩,And.right⟩,v,regular_stems h ω v,m,u,
      small_map h y c (fun _ d => h.transitive _ ω _ (c.2 _ d).1),⟨A,b,c,i⟩,h.subset q s,s⟩
  obtain ⟨_,_,_,_,p⟩ := exact_tree e r
  exact ⟨_,_,_,_,_,_,v,e.index,p⟩

end IU13B2.Dyadic.InternalTree
