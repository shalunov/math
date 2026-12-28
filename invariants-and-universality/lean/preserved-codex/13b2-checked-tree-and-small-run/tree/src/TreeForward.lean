import TreeApprox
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

theorem aligned_iff : Aligned V s m u v (Box V s m n w x y) ↔
    Same V m w u x ∧ Same V m w v y := by
  constructor
  · rintro ⟨_,_,_,_,e,b⟩
    obtain ⟨_,_,rfl,rfl,rfl,rfl⟩ := box_eq e
    exact b
  exact fun b => ⟨_,_,_,_,rfl,b⟩

theorem common (p : Same V m w u x) (q : Same V m r u y)
    (h : V.Map u m (C V)) (l : V.sub w r) : Same V m w x y :=
  fun _ _ _ b i j => chain (turn (p _ _ _ b (h.2 _ b).2 i)) (shrink (q _ _ _ b (h.2 _ b).2 j) l)

theorem branch_of_panel (b : Search V S a f B₀ T E) (h : Panel V a B₀ s m u v)
    (o : Stem V V.omega (C V) s) (a₀ : Valid V a) (idx : Index V a f)
    (c : V.mem s S) : ∃ z, Branch V T E z := by
  obtain ⟨A,t⟩ := V.cut T (push s (push m (push u (V.env v))))
    (fun r => Aligned V (r 1) (r 2) (r 3) (r 4) (r 0))
    (by unfold Aligned; repeat first | apply dBox | apply dSame | apply D.some | apply D.both)
  change ∀ z, V.mem z A ↔ V.mem z T ∧ Aligned V s m u v z at t
  have ne : ∃ x, V.mem x A := by
    obtain ⟨_,_,_,_,p,q⟩ := approx h o a₀ idx c V.laws.infinity.1.1 V.laws.infinity.1.1
    exact ⟨_,(t _).mpr ⟨(frame_mem b).mpr p,aligned_iff.mpr q⟩⟩
  refine Exists.imp (fun _ w => Branch.large w (fun _ a => ((t _).mp a).1))
    (serial_walk ne ?_)
  intro z hz
  obtain ⟨g,n,w,x,y,rfl,r,e⟩ := (t _).mp hz
  have l := (frame_mem b).mp g
  obtain ⟨d,i,j,m',p,q,k⟩ := approx h o a₀ idx c (V.laws.infinity.1.2 _ l.level) l.width
  have g' := (frame_mem b).mpr p
  refine ⟨_,(t _).mpr ⟨g',aligned_iff.mpr ⟨q,k⟩⟩,(b.links.2 _ _ g g').mpr ?_⟩
  exact ⟨_,_,_,_,_,_,_,_,_,_,rfl,rfl,rfl,m',common r q h.2.1 m',common e k h.2.2.1 m'⟩

theorem forward (b : Search V S a f B₀ T E) (k : StemCode.ValidStems W S)
    (a₀ : Valid V a) (idx : Index V a f) (z : Cross.Failure W a B₀) :
    ∃ r, Branch V T E r := by
  obtain ⟨s,m,u,v,p,q,r⟩ := (panels W).mp z
  exact branch_of_panel b r q a₀ idx ((k _).mpr ⟨p,q⟩)

end IU13B2.Dyadic.InternalTree
