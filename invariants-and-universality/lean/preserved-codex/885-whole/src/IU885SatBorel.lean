import IU885Saturation

/-! Both unions in the saturation proof are coded by sequences in the model. -/
namespace InvariantsUniversality.Internal884.Q885.Split
open ZF InvariantsUniversality.Internal884.Bind Transfer
open IU822Internal.Budget
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

variable {A B C D m n i j x y z F E : M} {a : Amount M}

theorem bor_sequence (f : MapOn F ωₘ E) (e : ∀ A, A ∈ₘ E ↔ Bor A) :
    IU845.BorelSequence ωₘ (power ωₘ) F := by
  refine ⟨?_,(graph845 f).2⟩
  intro p h
  obtain ⟨x,y,u,v,w⟩ := f.1 _ h
  exact ⟨x,y,u,(e _).mp v,w⟩

theorem miss_sequence (b : Outside A m B) :
    Bor B ∧ ∃ S, IU845.BorelSequence ωₘ (power ωₘ) S ∧ IU845.SeqUnion S B ∧
      (∀ i X, edge S i X → Miss A m i X) ∧
      (∀ i j X Y, i ∈ₘ j → edge S i X → edge S j Y → Sub X Y) := by
  obtain ⟨E,e⟩ := event_set M
  obtain ⟨S,g,h⟩ := graph_of (a:=ωₘ) (b:=E) (Miss A m) (by iu884_formula) (by
    intro i k
    obtain ⟨X,x⟩ := miss A m i
    obtain ⟨_,d⟩ := absent A m i
    exact ⟨X,(e _).mpr ((x.band d).borel k),x⟩)
    (fun _ _ _ _ a b => ZF.ext fun i => (a i).trans (b i).symm)
  have u : IU845.SeqUnion S B := by
    intro x
    constructor
    · intro v
      obtain ⟨t,i,k,f⟩ := (b _).mp v
      obtain ⟨X,p⟩ := miss A m i
      exact ⟨i,X,(h _ _).mpr ⟨k,p⟩,(p _).mpr ⟨t,f⟩⟩
    rintro ⟨i,X,r,l⟩
    obtain ⟨k,o⟩ := (h _ _).mp r
    obtain ⟨t,f⟩ := (o _).mp l
    exact (b _).mpr ⟨t,i,k,f⟩
  refine ⟨bor_union e g u,S,bor_sequence g e,u,fun _ _ r => ((h _ _).mp r).2,?_⟩
  intro i j X Y ij r l x hx
  obtain ⟨t,f⟩ := (((h _ _).mp r).2 x).mp hx
  obtain ⟨k,w⟩ := (h _ _).mp l
  exact (w _).mpr ⟨t,f.up (nat_trans _ k _ ij)⟩

theorem sat_borel (s : Solid A a) (c : Saturated A C) : Bor C := by
  obtain ⟨E,e⟩ := event_set M
  let P := fun m X => ∃ B, Outside A m B ∧ IU845.Diff (power ωₘ) B X
  have z := IU851.Join.host (model M)
  have o := IU851.Join.sameOmega (model M)
  obtain ⟨S,g,h⟩ := graph_of (a:=ωₘ) (b:=E) P (by iu884_formula) (by
    intro i _
    obtain ⟨B,b⟩ := outside A i
    obtain ⟨X,x⟩ := z.hasDiff (power ωₘ) B
    exact ⟨X,(e _).mpr (IU845.Borel.diff o (bor_full M) (miss_sequence b).1 z x),B,b,x⟩)
    (by
      rintro _ _ _ _ ⟨B,b,x⟩ ⟨D,d,y⟩
      obtain rfl : B = D := ZF.ext fun i => (b i).trans (d i).symm
      exact ZF.ext fun i => (x i).trans (y i).symm)
  apply bor_union e g
  intro x
  constructor
  · intro v
    obtain ⟨t,y,j,m,k,r⟩ := (c x).mp v
    obtain ⟨X,p⟩ := g.2.1 _ k
    obtain ⟨_,B,b,d⟩ := (h _ _).mp p
    refine ⟨m,X,p,(d _).mpr ⟨power_spec.mpr t,?_⟩⟩
    intro v'
    obtain ⟨_,n,l,_,f⟩ := (b _).mp v'
    exact f y j (fun i e => r i (nat_sub _ l _ e))
  rintro ⟨m,X,p,v⟩
  obtain ⟨k,B,b,d⟩ := (h _ _).mp p
  obtain ⟨t,u⟩ := (d _).mp v
  refine (c _).mpr ⟨power_spec.mp t,?_⟩
  by_contra l
  exact u ((b _).mpr ⟨power_spec.mp t,no_tail s k (power_spec.mp t)
    (fun y e q => l ⟨y,e,m,k,q⟩)⟩)

theorem sat_sub (c : Saturated A C) (l : IU845.Diff (power ωₘ) C D)
    (s : Solid A a) (k : m ∈ₘ ωₘ) (b : Outside A m B) : Sub D B := by
  intro x hx
  obtain ⟨t,v⟩ := (l _).mp hx
  exact (b _).mpr ⟨power_spec.mp t,no_tail s k (power_spec.mp t)
    (fun y e q => v ((c _).mpr ⟨power_spec.mp t,y,e,m,k,q⟩))⟩

