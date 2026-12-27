import IU4102DesignatedDiagram
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]

def Placed (w a L W C E A G K M P Base Sym Paths D : V) : Prop :=
  ∃ T, RecGraph placementProgram (placementEnvironment w a L W C E A G K M P Base Sym Paths) a T ∧
    PlaceProjection true T a D

def placedF (w a L W C E A G K M P Base Sym Paths D : Nat) : F :=
  ex <| both (both (rankFamF (a+1) 0) <| .all <| .all <|
    .imp (.mem 1 (a+3)) <| .imp (valF 2 1 0) <| ex <| both (pastF 3 2 0)
      (pairedPlacementF (w+4) (a+4) (L+4) (W+4) (C+4) (E+4) (A+4)
        (G+4) (K+4) (M+4) (P+4) (Base+4) (Sym+4) (Paths+4) 2 0 1))
    (placeProjectionF true 0 (a+1) (D+1))

theorem placedS (s : Nat → V) (w a L W C E A G K M P Base Sym Paths D : Nat) :
    sat (placedF w a L W C E A G K M P Base Sym Paths D) s ↔
      Placed (s w) (s a) (s L) (s W) (s C) (s E) (s A) (s G) (s K) (s M)
        (s P) (s Base) (s Sym) (s Paths) (s D) := by
  simp only [placedF,Placed,RecGraph,exS,andS,rankFamS,sat,valS,pastS,pairedPlacementS,
    placeProjectionS,push,placementProgramRead]

/-- The stage data can be recovered from the two final graphs without
an auxiliary parameter giving a choice of histories for each input. -/
theorem placedStages (H : ZF V) {w a L W C E A G K M P X B Base Sym Paths D J : V}
    (ha : ord a) (b : FixedBank w a L C E W P A G K M X B)
    (logical : LogicalAddressPlan w a C Base Sym Paths)
    (d : Placed w a L W C E A G K M P Base Sym Paths D) (dj : val B D J) :
    ∀ i, i ∈ a → ∃ R raw out, past J i R ∧ val D i raw ∧ val J i out ∧
      RankedRoster w C i out ∧ CausalPlacementValue w a L W C E A G K M P Base Sym Paths i R raw out := by
  obtain ⟨T,run,pr⟩ := d
  obtain ⟨D',J',pr',pj,_,ev⟩ := pairedRunOnExistingBanks H ha logical run
  have e := placeProjectionUnique H pr' pr
  subst D'
  have e := unique b.family ((b.eval D J').mpr ⟨(typed b.family dj).1,ev⟩) dj
  subst J'
  intro i ia
  obtain ⟨p,ip⟩ := total run.1 ia
  obtain ⟨U,pu,step⟩ := run.2 i p ia ip
  obtain ⟨R,raw,out,rr,pp,ht,cv⟩ :=
    (placementProgramRead w a L W C E A G K M P Base Sym Paths i U p).mp step
  exact ⟨R,raw,out,placementProjectionPast H ha pj ia pu rr,
    (pr.2 i raw).mpr ⟨ia,p,raw,out,ip,pp,rfl⟩,(pj.2 i out).mpr ⟨ia,p,raw,out,ip,pp,rfl⟩,ht,cv⟩

theorem uniquePlacement (H : ZF V) {w a L W C E Q A G K M P X B Base Sym Paths : V}
    (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedBank w a L C E W P A G K M X B)
    (logical : LogicalAddressPlan w a C Base Sym Paths) :
    ∃ D, D ∈ X ∧ ∀ U, Placed w a L W C E A G K M P Base Sym Paths U ↔ U = D := by
  obtain ⟨T,D,_,run,pr,_,dx,_⟩ := actualPlacementInExistingRawBank H hw ha lad tw b.spaced
    b.words b.layout logical b.defaults b.codes b.first b.second b.tags b.lifts b.reads b.raw b.eval
  refine ⟨D,dx,fun U => ⟨?_,fun eq => ⟨T,run,eq.symm ▸ pr⟩⟩⟩
  rintro ⟨S,s,ps⟩
  have tot := causalPlacementRecTotal H hw ha lad tw b.spaced b.words b.layout logical
    b.defaults b.codes b.first b.second b.tags b.lifts b.reads
  have e := recUnique H ha (.inr rfl) tot s run
  subst S
  exact placeProjectionUnique H ps pr

def FamilyPlacement (w a L W C E A G K M P F₀ F₁ F₂ x D : V) : Prop :=
  ∃ Base Sym Paths, val F₀ x Base ∧ val F₁ x Sym ∧ val F₂ x Paths ∧
    Placed w a L W C E A G K M P Base Sym Paths D

/-- One graph in the model, for every argument in an arbitrary internal
family of logical plans. No selection of representatives or external
choice of one raw witness per argument is required. -/
theorem uniformPlacement (H : ZF V) {w a L W C E Q A G K M P X B F₀ F₁ F₂ : V}
    {S : V → Prop} (hw : omega w) (ha : ord a) (lad : ladder w a L) (tw : tower w a L C E Q)
    (b : FixedBank w a L C E W P A G K M X B)
    (ins : internal S) (g₀ : fam F₀ S) (g₁ : fam F₁ S) (g₂ : fam F₂ S)
    (logical : ∀ x U V' T, val F₀ x U → val F₁ x V' → val F₂ x T → LogicalAddressPlan w a C U V' T) :
    ∃ f, graph f S (el X) ∧
      ∀ x D, val f x D ↔ S x ∧ FamilyPlacement w a L W C E A G K M P F₀ F₁ F₂ x D := by
  refine makeGraph H ins (FamilyPlacement w a L W C E A G K M P F₀ F₁ F₂)
    (ex <| both (pairF 1 2 0) <| ex <| ex <| ex <| both (valF 17 5 2) <|
      both (valF 18 5 1) <| both (valF 19 5 0) (placedF 6 7 8 9 10 11 12 13 14 15 16 2 1 0 3))
    (push w (push a (push L (push W (push C (push E (push A (push G (push K
      (push M (push P (push F₀ (push F₁ fun _ => F₂)))))))))))))
    (by intros; simp only [exS,andS,pairS,valS,placedS,FamilyPlacement,push]) ?_ ?_
  · rintro x D _ ⟨U,V',T,xu,xv,xt,p⟩
    obtain ⟨D',dx,e⟩ := uniquePlacement H hw ha lad tw b (logical x U V' T xu xv xt)
    exact ((e D).mp p).symm ▸ dx
  · intro x sx
    obtain ⟨U,xu⟩ := total g₀ sx
    obtain ⟨V',xv⟩ := total g₁ sx
    obtain ⟨T,xt⟩ := total g₂ sx
    obtain ⟨D,_,e⟩ := uniquePlacement H hw ha lad tw b (logical x U V' T xu xv xt)
    refine ⟨D,fun D' => ⟨?_,fun eq => ⟨U,V',T,xu,xv,xt,(e D').mpr eq⟩⟩⟩
    rintro ⟨U',V'',T',xu',xv',xt',p⟩
    have eu := unique g₀ xu' xu
    have ev := unique g₁ xv' xv
    have et := unique g₂ xt' xt
    subst U'; subst V''; subst T'
    exact (e D').mp p

end IU4102.Native
