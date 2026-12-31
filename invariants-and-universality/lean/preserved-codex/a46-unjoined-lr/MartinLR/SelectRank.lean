import MartinLR.RankPrograms

/-! A continuous cofinal selection for the shifted ordering programs.
The admissible chart family is an argument so the quantitative provider
can use its own simultaneous sections for the ordering alphabet. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open FirstJump.Internal (Cofinal AboveJump cone_cofinal)
open FirstJump.Minima.Internal (LexLE RandomMinimum EffectivelyClosed uniform_of_le vanLambalgen)
noncomputable section
namespace MartinLR
open Classical Computes Hyp
universe u
variable {M : Model.{u}} {x a m o K B : Real M} {P : Real M → Prop} {F : Real M → M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
variable {y z t r A : Real M} {Γ : Type u} {C : Ctx M Γ} {X Y : Γ → Real M}
open FirstJump.Minima.Internal (evenPart oddPart even_join odd_join)
open FirstJump.Internal.Shifted (AE Regular Names present ShiftEq AdjoinsAE NearFull)
open RR.Internal.Chart RR.Internal.Consumer
variable {b s v : Real M} {i j n w : N M}
open FirstJump.Internal.Shifted (Adjoins fair_adjoining joined_shift regular_ae joined_presentations
  presentD presentVarD regularD random_adjoin ae_swap BiRegion)
open Weighted (Ranked FiniteCost)
open FirstJump.Internal.Shifted (regularVarD nearFullD DefCollection Selected InCollection select_degree)
variable {Z U T L R : Γ → Real M} {I : Γ → N M} {G : Γ → Fn M}
open FirstJump.Internal.Shifted (codes_exist Codes sectionAt sectionD section_coordinates)
variable {L₀ : Real M → Real M → Prop} {o₀ : Recovery.AddressOrder M}

theorem pooledD (o : Recovery.AddressOrder M) (a : RV C X) (t : RV C Y) (z : RV C Z) :
    D C (fun s => Pooled o (X s) (Y s) (Z s)) := by
  have d : Region M Survivor := (effective_iff.mpr (survivor_closed (Hyp.pack (M:=M) (fun _ => False)))).region
  apply D.and (Recovery.envelopeD d a t z)
  apply D.allR
  let w := RV.view (V.last C)
  exact (Recovery.envelopeD d a.up t.up w).imp (o.lexD z.up w)

def RankCondition (b B m t v : Real M) (i : N M) :=
  Regular B t ∧ MartinLof (present b B t) m ∧
    NearFull (RankRow b B m t v (lo i)) (hi i)

theorem rankConditionD (a : RV C X) (c : RV C Y) (h : RV C Z) (t : RV C T)
    (v : RV C U) (i : Num C I) :
    D C (fun z => RankCondition (X z) (Y z) (Z z) (T z) (U z) (I z)) := by
  apply D.and (regularVarD c t)
  apply D.and (mlD (presentVarD a c t) h)
  apply nearFullD (P:=fun z => RankRow (X z) (Y z) (Z z) (T z) (U z) (lo (I z))) i.hi
  exact rankRowD a.up.up.up c.up.up.up h.up.up.up t.up.up.up v.up.up.up i.lo.up.up.up
    (RV.view (V.last C.up.up))

def AdmissibleRank (o : Recovery.AddressOrder M) (L₀ : Real M → Real M → Prop)
    (i : N M) (y v : Real M) :=
  ∃ b B t m, y = present b B t ∧ L₀ b B ∧ Pooled o b B m ∧ RankCondition b B m t v i

theorem rankCollectionD (o : Recovery.AddressOrder M) (d : BiRegion M L₀) :
    DefCollection M (AdmissibleRank o L₀) := by
  intro Γ C I X Y i x v
  unfold AdmissibleRank
  apply D.exR; apply D.exR; apply D.exR; apply D.exR
  let b := (RV.view (V.last C)).up.up.up
  let u := (RV.view (V.last C.up)).up.up
  let t := (RV.view (V.last C.up.up)).up
  let m := RV.view (V.last C.up.up.up)
  exact (Representation.eqD x.up.up.up.up (presentVarD b u t)).and
    ((d b u).and ((pooledD o b u m).and (rankConditionD b u m t v.up.up.up.up i.up.up.up.up)))

theorem select_rank (ad : AD M) (dc : DC M) (f : DegreeMap F) (growth : OnCone (Raises F))
    (p : OnCone (Preserves F)) (k : Full K)
    (q : OnCone (fun x => TLe K x ∧ FreshAt K F x))
    (d : BiRegion M L₀) (sec : ∀ b, ∃ B, Coordinates B ∧ L₀ b B) :
    ∃ i g, Selected (InCollection F (AdmissibleRank (suffixOrder k) L₀) i) g := by
  obtain ⟨a,h⟩ := fresh_shift ad dc f growth p k q
  apply select_degree ad dc f (rankCollectionD _ d)
  intro x
  let b := join a x
  obtain ⟨B,c,l⟩ := sec b
  obtain ⟨m,u⟩ := pool_exists (suffixOrder k) b c
  obtain ⟨t,⟨z,y⟩,j⟩ := ((pool_mark c u).1.both (h b (join_l _ _) B c m u)).exists_mem
  obtain ⟨v,e⟩ := f.2.1 (present b B t)
  obtain ⟨i,w,r⟩ := row_program ad c u e j
  refine ⟨present b B t,(join_r a x).trans (join_l _ _),cp i w,v,e,b,B,t,m,rfl,l,u,z,y.1,?_⟩
  rw [lo_cp,hi_cp]
  exact r

theorem concrete_selection (ad : AD M) (dc : DC M) (f : DegreeMap F)
    (growth : OnCone (Raises F)) (p : OnCone (Preserves F)) (k : Full K)
    (q : OnCone (fun x => TLe K x ∧ FreshAt K F x)) :
    ∃ E i g, Codes E ∧
      Selected (InCollection F (AdmissibleRank (suffixOrder k) (sectionAt E)) i) g := by
  obtain ⟨E,c⟩ := codes_exist M
  obtain ⟨i,g,h⟩ := select_rank ad dc f growth p k q (fun b B => sectionD E b B) (by
    intro b
    obtain ⟨B,l⟩ := c.sections ad b
    exact ⟨B,section_coordinates _ _ _ l,l⟩)
  exact ⟨E,i,g,c,h⟩

end MartinLR
