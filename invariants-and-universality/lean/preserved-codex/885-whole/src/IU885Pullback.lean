import IU885Prefixes

/-! Measurability of the actual block map for the original Borel algebra. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {Q p W ρ F R g C A x y B i m r G D X Y U S E : M}

abbrev Bor (A : M) := IU845.Borel ωₘ (power ωₘ) A
abbrev Back (G A X : M) := IU845.Pre (power ωₘ) G A X

theorem back (G A : M) : ∃ X, Back G A X :=
  separation (power ωₘ) (fun x => ∃ y, edge G x y ∧ y ∈ₘ A) (by iu884_formula)

theorem back_unique (a : Back G A X) (b : Back G A Y) : X = Y :=
  ZF.ext fun x => (a x).trans (b x).symm

theorem back_read (g' : MapOn G (power ωₘ) (power ωₘ)) (h : Back G A X)
    (e : edge G x y) : x ∈ₘ X ↔ y ∈ₘ A := by
  constructor
  · intro u
    obtain ⟨_,_,j,v⟩ := (h _).mp u
    exact g'.2.2 _ _ _ j e ▸ v
  · exact fun v => (h _).mpr ⟨(g'.val e).1,y,e,v⟩

theorem back_sub (g' : MapOn G (power ωₘ) (power ωₘ)) (a : Back G A X)
    (b : Back G B Y) (e : Sub A B) : Sub X Y := by
  intro x u
  obtain ⟨_,_,j,v⟩ := (a _).mp u
  exact (back_read g' b j).mpr (e _ v)

theorem back_seq (f : MapOn F ωₘ S) (e : ∀ A, A ∈ₘ S → ∃ X, X ∈ₘ E ∧ Back G A X)
    (u : Back G B U) (v : ∀ x, x ∈ₘ B ↔ ∃ i A, edge F i A ∧ x ∈ₘ A) :
    ∃ H, MapOn H ωₘ E ∧ ∀ x, x ∈ₘ U ↔ ∃ i A, edge H i A ∧ x ∈ₘ A := by
  obtain ⟨H,t,w⟩ := graph_of (a:=ωₘ) (b:=E)
    (fun i X => ∃ A, edge F i A ∧ Back G A X) (by iu884_formula) (by
      intro i k
      obtain ⟨A,a⟩ := f.2.1 _ k
      obtain ⟨X,d,p⟩ := e _ (f.val a).2
      exact ⟨X,d,A,a,p⟩) (by
      rintro _ _ _ _ ⟨_,l,a⟩ ⟨_,r,b⟩
      obtain rfl := f.2.2 _ _ _ l r
      exact back_unique a b)
  refine ⟨H,t,fun x => ?_⟩
  constructor
  · intro z
    obtain ⟨hx,y,j,r⟩ := (u _).mp z
    obtain ⟨i,A,a,k⟩ := (v _).mp r
    obtain ⟨X,_,p⟩ := e _ (f.val a).2
    exact ⟨i,X,(w _ _).mpr ⟨(f.val a).1,A,a,p⟩,(p _).mpr ⟨hx,y,j,k⟩⟩
  rintro ⟨i,X,a,k⟩
  obtain ⟨_,A,l,p⟩ := (w _ _).mp a
  obtain ⟨hx,y,j,r⟩ := (p _).mp k
  exact (u _).mpr ⟨hx,y,j,(v _).mpr ⟨i,A,l,r⟩⟩

theorem map_weaken (s : MapOn F ωₘ E) (l : Sub E S) : MapOn F ωₘ S := by
  refine ⟨?_,s.2⟩
  intro p h
  obtain ⟨x,y,b,k,e⟩ := s.1 p h
  exact ⟨x,y,b,l _ k,e⟩

theorem bor_union (e : ∀ A, A ∈ₘ E ↔ Bor A) (h : MapOn F ωₘ E)
    (v : ∀ x, x ∈ₘ B ↔ ∃ i A, edge F i A ∧ x ∈ₘ A) : Bor B := by
  constructor
  · intro x u
    obtain ⟨_,A,t,r⟩ := (v _).mp u
    exact ((e A).mp (h.val t).2).1 x r
  intro S s b
  have l : Sub E S := fun A k => ((e A).mp k).2 S s b
  exact s.2.2.2 F B (graph845 (map_weaken h l)) v

theorem bor_full (M : Type u) [lang.Structure M] [ZF M] : Bor (power (ωₘ : M)) :=
  ⟨sub_self _,fun _ s _ => s.2.1⟩

theorem pull_borel (v : JointSeries C g F R) (g' : MapOn G (power ωₘ) (power ωₘ))
    (t : ∀ x y, edge G x y → ReadBlocks R x y) (b : Bor B) (u : Back G B U) : Bor U := by
  obtain ⟨E,e⟩ := event_set M
  obtain ⟨S,s⟩ := separation (power (power ωₘ)) (fun A => ∃ X, X ∈ₘ E ∧ Back G A X)
    (by iu884_formula)
  have d : IU845.Sigma ωₘ (power ωₘ) S := by
    refine ⟨fun _ l => power_spec.mp ((s _).mp l).1,?_,?_,?_⟩
    · refine (s _).mpr ⟨power_spec.mpr (sub_self _),_,(e _).mpr (bor_full M),fun x =>
        ⟨fun h => ?_,And.left⟩⟩
      obtain ⟨y,y'⟩ := g'.2.1 _ h
      exact ⟨h,y,y',(g'.val y').2⟩
    · intro A Z r a
      obtain ⟨_,X,k,p⟩ := (s _).mp r
      obtain ⟨Y,l⟩ := (IU851.Join.host (model M)).hasDiff (power ωₘ) X
      have y' := IU845.Borel.diff (IU851.Join.sameOmega (model M)) (bor_full M)
        ((e _).mp k) (IU851.Join.host (model M)) l
      refine (s _).mpr ⟨power_spec.mpr (fun _ z => ((a _).mp z).1),Y,(e _).mpr y',?_⟩
      intro x
      constructor
      · intro h
        obtain ⟨hx,n⟩ := (l x).mp h
        obtain ⟨y,y'⟩ := g'.2.1 _ hx
        exact ⟨hx,y,y',(a _).mpr ⟨(g'.val y').2,fun p' => n ((back_read g' p y').mpr p')⟩⟩
      rintro ⟨hx,y,y',z⟩
      exact (l _).mpr ⟨hx,fun p' => ((a _).mp z).2 ((back_read g' p y').mp p')⟩
    intro f Z h w
    have l := map845 h
    obtain ⟨Y,j⟩ := back G Z
    obtain ⟨H,q,o⟩ := back_seq (E:=E) l (fun _ a => ((s _).mp a).2) j w
    refine (s _).mpr ⟨power_spec.mpr ?_,Y,(e _).mpr (bor_union e q o),j⟩
    intro x z
    obtain ⟨_,A,b',k⟩ := (w _).mp z
    exact power_spec.mp ((s _).mp (l.val b').2).1 _ k
  have c : B ∈ₘ S := by
    apply b.2 S d
    intro n r A k _ j
    obtain ⟨X,h⟩ := origin R n r
    exact (s _).mpr ⟨power_spec.mpr (fun _ l => ((j _).mp l).1),
      X,(e _).mpr (h.borel v k),pre_cell g' t j h⟩
  obtain ⟨_,A,l,j⟩ := (s B).mp c
  exact back_unique j u ▸ (e A).mp l

