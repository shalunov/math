import IU4102TreeRoster
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}

def MovedRank (w L W U D i g : V) : Prop :=
  ∃ f, val D i f ∧ MovedRoster w L W U i f g

def movedRankF (w L W U D i g : Nat) : F :=
  ex (both (valF (D+1) (i+1) 0)
    (movedRosterF (w+1) (L+1) (W+1) (U+1) (i+1) 0 (g+1)))

theorem movedRankS (s : Nat → V) (w L W U D i g : Nat) :
    sat (movedRankF w L W U D i g) s ↔
      MovedRank (s w) (s L) (s W) (s U) (s D) (s i) (s g) := by
  simp only [movedRankF,MovedRank,exS,andS,valS,movedRosterS,push]

def MovedDiagram (w a L W U D D' : V) : Prop :=
  fam D' (el a) ∧ ∀ i g, val D' i g ↔ i ∈ a ∧ MovedRank w L W U D i g

def movedDiagramF (w a L W U D D' : Nat) : F :=
  both (rankFamF a D') (.all (.all (iffF (valF (D'+2) 1 0) (both (.mem 1 (a+2))
    (movedRankF (w+2) (L+2) (W+2) (U+2) (D+2) 1 0)))))

theorem movedDiagramS (s : Nat → V) (w a L W U D D' : Nat) :
    sat (movedDiagramF w a L W U D D') s ↔
      MovedDiagram (s w) (s a) (s L) (s W) (s U) (s D) (s D') := by
  simp only [movedDiagramF,MovedDiagram,andS,rankFamS,sat,iffS,valS,movedRankS,push]

theorem TreeAction.diagram (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (raw : RawAddressData w a D) :
    ∃ D', RawAddressData w a D' ∧ ∀ T, MovedDiagram w a L W U D T ↔ T = D' := by
  obtain ⟨D',gg,eg⟩ := codedGraph (A := el a) (T := fun _ => True) H ⟨a,fun _ => Iff.rfl⟩
    (MovedRank w L W U D) (movedRankF 2 3 4 5 6 1 0) (push w (push L (push W (push U (fun _ => D)))))
    (by intros; simp only [movedRankS,push])
    (by
      intro i ia
      obtain ⟨f,df⟩ := total raw.family ia
      obtain ⟨g,_,eq⟩ := per.roster H trees ia (raw.roster df)
      refine ⟨g,trivial,fun t => ⟨?_,fun e => ⟨f,df,(eq t).mpr e⟩⟩⟩
      rintro ⟨u,du,move⟩
      have eu := unique raw.family du df
      subst u
      exact (eq t).mp move)
  have atRow {i g : V} (dg : val D' i g) : TypedRoster w i g := by
    obtain ⟨ia,f,df,move⟩ := (eg i g).mp dg
    obtain ⟨h,gh,eq⟩ := per.roster H trees ia (raw.roster df)
    exact ((eq g).mp move).symm ▸ gh
  have ok : MovedDiagram w a L W U D D' := ⟨gg,eg⟩
  exact ⟨D',⟨gg,fun _ _ dg zi => graphWiden (atRow dg) (fun _ shape => shape.1 zi),
    fun _ j _ dg ji => graphWiden (atRow dg) (fun _ shape => shape.2.1 j ji),
    fun _ _ dg li => graphWiden (atRow dg) (fun _ shape => shape.2.2 li)⟩,
    fun t => ⟨fun h => graphValUnique H h.1 gg fun i f => (h.2 i f).trans (eg i f).symm,
      fun e => e.symm ▸ ok⟩⟩

theorem MovedDiagram.rank (move : MovedDiagram w a L W U D D') (raw : RawAddressData w a D)
    (df : val D i f) (dg : val D' i g) : MovedRoster w L W U i f g := by
  obtain ⟨_,b,db,mb⟩ := (move.2 i g).mp dg
  exact (unique raw.family db df) ▸ mb

theorem TreeAction.diagramReverse (H : ZF V) (per : TreeAction w a L W U)
    (inv : TreeAction w a L W U') (rev : ∀ i l k, rel U' i l k ↔ rel U i k l)
    (trees : AddressTrees w a L W) (raw : RawAddressData w a D)
    (raw' : RawAddressData w a D') (move : MovedDiagram w a L W U D D') :
    MovedDiagram w a L W U' D' D := by
  refine ⟨raw.family,?_⟩
  intro i f
  constructor
  · intro df
    have ia := (typed raw.family df).1
    obtain ⟨g,dg⟩ := total raw'.family ia
    exact ⟨ia,g,dg,per.rosterReverse H inv rev trees ia (raw.roster df) (move.rank raw df dg)⟩
  · rintro ⟨ia,g,dg,back⟩
    obtain ⟨f',df⟩ := total raw.family ia
    have back' := per.rosterReverse H inv rev trees ia (raw.roster df) (move.rank raw df dg)
    obtain ⟨z,_,eq⟩ := inv.roster H trees ia (raw'.roster dg)
    exact (((eq f').mp back').trans ((eq f).mp back).symm) ▸ df

theorem TreeAction.fullRange (H : ZF V) (per : TreeAction w a L W U)
    (trees : AddressTrees w a L W) (space : ∀ D, D ∈ X ↔ RawAddressData w a D) :
    ∃ r, graph r (el X) (el X) ∧ inj r ∧ onto r (el X) ∧
      ∀ D D', val r D D' ↔ D ∈ X ∧ MovedDiagram w a L W U D D' := by
  obtain ⟨r,gr,read⟩ := codedGraph (A := el X) (T := el X) H ⟨X,fun _ => Iff.rfl⟩
    (MovedDiagram w a L W U) (movedDiagramF 2 3 4 5 6 1 0)
    (push w (push a (push L (push W (fun _ => U))))) (by intros; simp only [movedDiagramS,push])
    (by
      intro D h
      obtain ⟨D',raw,eq⟩ := per.diagram H trees ((space D).mp h)
      exact ⟨D',(space D').mpr raw,eq⟩)
  obtain ⟨U',inv,rev⟩ := per.inverse H
  refine ⟨r,gr,?_,?_,read⟩
  · intro D T D' dd td
    have raw' := (space D').mp (typed gr dd).2
    obtain ⟨v,_,ev⟩ := inv.diagram H trees raw'
    have back {D : V} (move : val r D D') : MovedDiagram w a L W U' D' D :=
      per.diagramReverse H inv rev trees ((space D).mp (typed gr move).1) raw' ((read D D').mp move).2
    exact ((ev D).mp (back dd)).trans ((ev T).mp (back td)).symm
  · intro D' dx
    have raw' := (space D').mp dx
    obtain ⟨D,raw,eq⟩ := inv.diagram H trees raw'
    exact ⟨D,(read D D').mpr ⟨(space D).mpr raw,inv.diagramReverse H per
      (fun i l k => (rev i k l).symm) trees raw' raw ((eq D).mpr rfl)⟩⟩


end IU4102.Native
