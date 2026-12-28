import WeftSection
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

theorem added_true (h : SectionData V A L K π x L' K')
    (r : V.mem y (C V)) (d : Settled V (V.succ A) L' K' y (V.succ A) F) :
    V.mem A F := by
  have b : V.mem A (V.succ A) := (V.mem_succ _ _).mpr (.inr rfl)
  apply (d.2 _ b).mpr
  constructor
  · rintro ⟨_,m,i⟩
    exact not_self ((h.2.2 _ _ b ((V.laws.power_spec _ _).mp r _ m)).mp i).1
  rintro ⟨_,m,i,_⟩
  exact not_self ((h.1.2 _ _ b m).mp i).1

theorem dark_fixed (h : SectionData V A L K π x L' K') (u : V.mem A F)
    (r : V.mem y (C V)) (m : V.mem i A) (j : JoinBits V π x y t) :
    Dark V (V.succ A) L' K' y F i ↔ Dark V A L K t F i := by
  have b : V.mem i (V.succ A) := (V.mem_succ _ _).mpr (.inl m)
  unfold Dark
  rw [join_hits j]
  have e : (∃ n, V.mem n y ∧ V.atPair K' i n) ↔ pinned V π K V.one y i :=
    exists_congr fun _ => and_congr_right fun a =>
      (h.2.2 _ _ b ((V.laws.power_spec _ _).mp r _ a)).trans (and_iff_right m)
  rw [e]
  constructor
  · rintro ⟨a,k⟩
    constructor
    · rintro (p|p)
      · have z : V.mem A (V.succ A) := (V.mem_succ _ _).mpr (.inr rfl)
        exact k ⟨A,z,(h.1.2 _ _ b z).mpr ⟨m,.inr ⟨rfl,p⟩⟩,u⟩
      exact a p
    rintro ⟨l,f,g,q⟩
    have v : V.mem l (V.succ A) := (V.mem_succ _ _).mpr (.inl f)
    exact k ⟨l,v,(h.1.2 _ _ b v).mpr ⟨m,.inl ⟨f,g⟩⟩,q⟩
  rintro ⟨a,k⟩
  refine ⟨fun q => a (.inr q),?_⟩
  rintro ⟨l,f,g,q⟩
  exact ((h.1.2 _ _ b f).mp g).2.elim (fun w => k ⟨l,w.1,w.2,q⟩) (fun w => a (.inl w.2))

theorem section_value (w : Circuit V A L R f) (h : SectionData V A L K π x L' K')
    (r : V.mem y (C V)) (m : V.mem i A) (j : JoinBits V π x y t) :
    Lit V (V.succ A) L' K' y i ↔ Lit V A L K t i := by
  obtain ⟨_,_,q⟩ := section_rank w h
  obtain ⟨F,d,z⟩ := solved q K' y
  have a : Settled V A L K t A F :=
    ⟨⟨refl _,fun _ _ _ i _ => i⟩,fun _ n =>
      (d.2 _ ((V.mem_succ _ _).mpr (.inl n))).trans (dark_fixed h (added_true h r d) r n j)⟩
  have b := (V.mem_succ A i).mpr (.inl m)
  have l := ((z i).trans (and_iff_right b)).symm
  exact l.trans ⟨fun o => ⟨A,F,a,m,o⟩,fun ⟨_,_,c,n,p⟩ => (together w a c m n).mpr p⟩

end IU13B2.Dyadic.InternalTree.Loom
