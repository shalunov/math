import RelayBoundOpen
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}
variable {O' : IU11121.Forcing.Order V.toSets} {M' : Presentation O'}
variable {liftTo : ∀ {B : Set V.obj}, Generic O' B → Set V.obj}
variable {goBack : ∀ {G : Set V.obj}, Generic O G → Set V.obj}

theorem openPanel.encode {a : Plate V} (h : signedPanel V forms π S P L r₀ a)
    (t : V.isTrans S) (b : openPanel V φ l forms S P L r₀ π z x y β)
    (g : Grid V π) (m : V.mem z (C V)) (v : V.mem x (C V)) (u : V.mem y (C V)) :
    openDigits V φ l forms a π z x y β := by
  obtain ⟨U,Y,Q,R,B,q,s,n,j,i,p,f,y',w⟩ := b
  have ω := j.pair.sub _ j.omega
  obtain ⟨d,r,e⟩ := make_diagram g j.pair.extension n ω
  obtain ⟨D,Q₀,R₀,F,c,o,k,rfl,rfl,rfl⟩ := j.pair.write g e
  obtain ⟨H,x₀⟩ := e.all_numbers g ω
  obtain ⟨b₀,b₁,b₂⟩ := e.onto _ ω
  have b₃ := (k.2 _).mpr ⟨b₁,by rw [b₂]; exact j.omega⟩
  have p₀ := (j.pair.generic.inside q p).1
  obtain ⟨q₀,n₀,rfl⟩ := e.onto _ (j.pair.sub _ p₀)
  have old (a : Fin 24) : V.mem (s a) U := by
    have z₀ := j.enters a.val
    simpa only [readWindow,dite_eq_left a.isLt] using z₀
  choose slots ok id' using fun a => e.onto _ (j.pair.sub _ (old a))
  have eq : V.app d ∘ slots = s := funext id'
  have y₀ (a) := (k.2 _).mpr ⟨ok a,by rw [id']; exact old a⟩
  have z' := (pairedWindow (l := decidingLaws l) (β := β) o e k j.pair g x₀ b₃ b₂ y₀ m v u).mpr
    (by rw [eq]; exact ⟨j,i⟩)
  have ne := (V.laws.power_spec _ _).mp o.column.1
  refine ⟨_,_,_,_,_,_,_,_,q₀,_,z'.1,z'.2,(k.2 _).mpr ⟨n₀,p₀⟩,(e.bit _ _ n₀ o.filter).mpr p,?_ ,
    h.write g t e k (ne _ o.carrier) (ne _ o.order) ok y' (by rw [eq]; exact w)⟩
  apply everyReading.digits e o.column k
  rw [eq,b₂]
  exact f

theorem copy_certified (M : Presentation O) (r : GraphReader V)
    (w : alphabet V J S) (g : Grid V π) (m : V.mem z (C V))
    (v : V.mem x (C V)) (u : V.mem y (C V))
    (a : readsGraph M r Q₀ R₀ p q τ) (β : Prop)
    (k : codedPossible M r π z x y β)
    (h : readSide M (probes V r π z x y) (decidingLaws l)) (forms : List Formula)
    [Countable V.obj] :
    openPanel V (certifiedProbe (registered V π z) β) l forms S M.carrier M.edges (refArgs V r π z) π z x y β := by
  let s := probes V r π z x y
  let φ := certifiedProbe (registered V π z) β
  have t : canEvaluate M φ s := by
    obtain ⟨j,e,b⟩ := k
    exact ⟨j,e,fun {_} i y₀ => (evaluated_cert M i r (a.2.2 i).1 g _ _ _ _).mp (b i y₀)⟩
  obtain ⟨X,A,U,f,B,Y,G,q',e,c,d,b,o,q₀,i,_⟩ :=
    sample_decision M (graph_slots _ _ _ _ _) t (decidingLaws l ++ forms) w.small
  have f₀ := e.hull.c
  have hw := (f₀.maps.1.2 _ f₀.hull.nat).1
  rw [f₀.omega] at hw
  let σ : Fin 24 → V.obj := fun n => s n.val
  have eq : readWindow (V.app f ∘ σ) = V.app f ∘ s :=
    (window_map (V.app f) σ).trans (congrArg (fun u => V.app f ∘ u) (window_arguments r π z x y))
  refine ⟨U,Y,V.app f M.carrier,V.app f M.edges,B,q',V.app f ∘ σ,e.small,?_,
    f₀.grid g (d 4),q₀,fixedDecision.readings ?_,e.hull.covers w.transitive c,?_⟩
  · rw [eq]
    refine ⟨b,hw,fun n => (f₀.maps.1.2 _ (d n)).1,f₀.real m (d 5),f₀.real v (d 6),
      f₀.real u (d 7),?_,(inside_both _ _ _ _ _).mp i |>.1⟩
    intro θ z'
    have h₁ := (e.hull.sat (r₀ := requestSlots V M.carrier M.edges s)
      (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ z'))))
      (in_push _ (in_push _ d e.elect.hasL) e.elect.hasP)).mpr (h θ z')
    unfold requestSlots at h₁ ⊢
    change Sat V U (V.app f ∘ push M.carrier (push M.edges s)) θ at h₁
    rw [compose_pair] at h₁
    exact h₁
  · rw [eq]; exact o
  rw [eq]
  have k' := e.hull.resolves e.elect.hasP e.elect.hasL d w.transitive c (l := forms)
    (fun _ n => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ n))))
  intro u m θ n
  unfold refArgs
  rw [probe_clear,←probe_clear r π z x y]
  exact k' _ m _ n

end IU13B2.Dyadic.InternalTree.Loom
